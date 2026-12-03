"""Independent checks through point-pair enumeration and explicit representations."""
import bisect
from collections import Counter
import csv
import itertools
import json
import math
import random
import numpy as np
from families import DATA
from measure import harmonic_profile, reach_masks, variation
from sidon import conflicts,ask


def pairs_by_sum(a,b,n,cyclic):
    m=n+1
    layers=[[] for _ in range(m if cyclic else 2*n+1)]
    for x in a:
        for y in b:
            layers[(x+y)%m if cyclic else x+y].append(x)
    return layers


def direct_mask(layers,n,h,base,cyclic):
    m=n+1
    start=sorted(layers[base])
    if not start:
        return 0
    if cyclic:
        start=[x-m for x in start]+start
    mask=1
    for s in range(1,h+1):
        for x in layers[(base+s)%m if cyclic else base+s]:
            i=bisect.bisect_right(start,x)-1
            if i>=0 and start[i]>=x-s:
                mask|=1<<s
                break
    return mask


def direct_cost(x,y,u,v,m):
    if not m:
        return max(0,x-u,y-v)
    # List both lifts for the first increment; the second must complete a total of one.
    diffs=[u-x+j*m for j in [-1,0,1]]
    return min(max(0,-d,d-1) for d in diffs)


def tiny_checks():
    n=6
    sets=[[i for i in range(n+1) if k & (1<<i)] for k in range(1,1<<(n+1))]
    tested=0
    for cyclic in [False,True]:
        for i,a in enumerate(sets):
            for b in [a,sets[(13*i+4)%len(sets)]]:
                layers=pairs_by_sum(a,b,n,cyclic)
                result=reach_masks(a,b,n,n//2,cyclic)
                assert result==[direct_mask(layers,n,n//2,t,cyclic) for t in range(n+1)]
                if all(layers[t] for t in range(n//2,n+1)):
                    seqs=[[(x,(t-x)%(n+1) if cyclic else t-x) for x in layers[t]]
                          for t in range(n//2,n+1)]
                    best=min(sum(direct_cost(*s,*u,n+1 if cyclic else 0) for s,u in zip(path,path[1:]))
                             for path in itertools.product(*seqs))
                    assert best==variation(a,b,n,cyclic)
                tested+=1
    return tested


def kernel_checks():
    tested=0
    for bits in range(1,1<<7):
        a=[i for i in range(7) if bits & (1<<i)]
        d=Counter(c-b for c in a for b in a)
        energy=sum(x*x for x in d.values())
        for L in [0,.5,2,11]:
            direct=sum(1/(c+z-b-y) for b,y,c,z in itertools.product(a,repeat=4)
                       if c+z>b+y and max(0,b-c,y-z)<=L*(c+z-b-y))
            dual=sum(x*y/(u+v) for u,x in d.items() for v,y in d.items()
                     if u+v>0 and max(0,-u,-v)<=L*(u+v))
            assert abs(direct-dual)<1e-8 and dual<=(50+2*math.log1p(L))*energy
            tested+=1
    return tested


def check_sidon():
    for points,m in [([0,1,2,3,5,8],0),([0,1,2,3,5,8],10)]:
        best=0
        for k in range(1,len(points)+1):
            for s in itertools.combinations(points,k):
                sums=[(a+b)%m if m else a+b for a,b in itertools.combinations_with_replacement(s,2)]
                if len(set(sums))==len(sums):
                    best=max(best,k)
        for k in range(1,len(points)+1):
            status,_=ask(points,m,k,conflicts(points,m))
            assert status==('SAT' if k<=best else 'UNSAT')


def verify():
    rows=list(map(json.loads,(DATA/'sets.jsonl').read_text().splitlines()))
    with (DATA/'metrics.csv').open() as f:
        metrics={r['id']:r for r in csv.DictReader(f)}
    data=np.load(DATA/'profiles.npz')
    assert len(rows)==len(metrics) and len(data.files)==3*len(rows)
    roots_checked=pairs_checked=0
    for row in rows:
        key=row['id']
        n,a,b,cyclic=row['N'],row['A'],row['B'],row['cyclic']
        layers=pairs_by_sum(a,b,n,cyclic)
        r=[len(g) for g in layers]
        assert np.array_equal(r,data[key+'__r']) and all(r[:n+1])
        pairs_checked+=len(a)*len(b)
        met=metrics[key]
        assert max(r)==int(met['global_peak'])
        assert sum(v*v for v in r)==int(met['energy'])
        assert sum(data[key+'__carries'])==sum(r[:n+1])
        if row['family']=='c':
            assert all(x==1 for x in r[:n+1])
        if row['family']=='b-curve':
            assert max(r)<=128
        if row['family']=='aux-mixed':
            assert max(r)==int(key[5])
        if row['family']=='a-capmatch':
            partner='circle'+str(n+1)+'-'+key.split('-')[-1]
            assert int(met['global_peak'])==int(metrics[partner]['global_peak'])
        h=n//2
        # Complete independent comparison of every offset at these starting sums.
        rng=random.Random(n)
        origins=range(n+1) if n<=100 else {0, min(n,math.isqrt(n)),n//4,n//2,n,*[rng.randrange(n+1) for _ in range(3)]}
        for t in origins:
            mask=direct_mask(layers,n,h,t,cyclic)
            harmonic=sum(1/k for k in range(1,h+1) if (mask>>k)&1)
            assert abs(harmonic-data[key+'__reach'][t])<1e-10,(key,t,harmonic)
            roots_checked+=1
    tiny=tiny_checks()
    kernels=kernel_checks()
    check_sidon()
    # Rotating a circle relabels the starting sum by twice the shift.
    for row in [r for r in rows if r['id'] in ['fold32','curve11','circle64-19']]:
        n,a=row['N'],row['A']
        rshift=7
        other=sorted((x+rshift)%(n+1) for x in a)
        v=harmonic_profile(reach_masks(other,other,n,n//2,True),n//2)
        assert np.allclose(v,np.roll(data[row['id']+'__reach'],2*rshift))
    print(f'{len(rows)} records; {pairs_checked} ordered pairs; {roots_checked} full harmonic profiles at individual roots')
    print(f'{tiny} small (ordered pair of sets, domain) checks; {kernels} signed kernel counts; Sidon SAT vs exhaustive enumeration; 3 rotation checks')


if __name__=='__main__':
    verify()
