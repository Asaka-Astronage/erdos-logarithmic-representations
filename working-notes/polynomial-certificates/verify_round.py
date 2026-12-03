"""Check stored witnesses using direct ordered sums and Boolean cube evaluation."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

sys.path[:0]=[str(Path('../20261202-0012_et_ge2_r3').resolve()),
              str(Path('../20261202-0053_et_ge2_r4').resolve())]
from verify_controls import raw_lift
import verify_homotopy

def maps():
    for case in json.loads(Path('bipartite_maps.json').read_text()):
        palette=set(case['tags'])
        def boundary(labels,points,k,m,n):
            for P in combinations(points,2*k):
                target,rem=divmod(sum(P),k)
                if rem or not m<=target<=n or target in labels:
                    continue
                if not all((target-v in P and (v in palette)!=(target-v in palette)) for v in P):
                    continue
                ext=tuple(sorted(labels+(target,)))
                yield (ext,tuple(i for i in points if i not in P)),(-1)**ext.index(target)
        verify_homotopy.boundary=boundary
        verify_homotopy.read_case(case)
        for old,n,index in case['events']:
            def passes(a):
                h=n-a
                if not 0<a<h<=case['n'] or a in old or h in old or h in palette:
                    return False
                pairs=Counter(u+v for u,v in combinations([*old,a,h],2)
                              if (u in palette)!=(v in palette))
                return all(pairs[t]==1 for t in [a+v for v in old if v not in palette]
                           +[h+v for v in old if v in palette])
            assert passes(case['tags'][index]) and not any(passes(v) for v in case['tags'][:index])
        print('first compatible choices independently checked',len(case['events']))
    # The secondary symbol removes a high-high edge of the same target.
    n=24; A={1,3,5}; points=(1,3,7,17,21,23)
    assert 7+17==n and (7 not in A and 17 not in A)
    ordered=[s for s in combinations(points,4) if sum(s)==2*n and all(n-x in s for x in s)]
    assert len(ordered)==3 and sum(sum(v in A for v in s)==2 for s in ordered)==1
    print('primary symbol three blocks, secondary symbol one')

def superset_zeta(values,sign):
    arr=values.copy()
    h=1
    while h<len(arr):
        for j in range(len(arr)):
            if not j&h:
                arr[j]+=sign*arr[j|h]
        h*=2
    return arr

def check_slice(path,mutate=False):
    data=json.loads(path.read_text())
    free=data['free']; fixed=set(data['fixed']); w=len(free); p=data.get('p',0)
    assert len(set(free))==w and not fixed&set(free) and 0 in fixed
    assert all(0<=v<=56 for v in [*fixed,*free])
    moments=[0]*(1<<w)
    for m,c in data['moment'].items(): moments[int(m)]=c
    mass=moments[0]
    if mutate: moments[0]+=1
    weights=superset_zeta(moments,-1)
    assert sum(weights)==moments[0]
    checks=0
    totals=[[0]*(1<<w) for _ in range(57)]
    for mask,wt in enumerate(weights):
        if not wt:continue
        points=fixed|{a for j,a in enumerate(free) if mask>>j&1}
        counts=Counter(x+y for x in points for y in points)
        for n in range(1,57):
            totals[n][mask]=wt*prod(counts[n]-i for i in range(1,5))
    for n in range(1,57):
        vals=superset_zeta(totals[n],1)
        for mask,v in enumerate(vals):
            if mask.bit_count()>data['b']:continue
            checks+=1
            if (v%p if p else v):return False
    assert mass and (not p or mass%p!=0)
    print(path,'validated',checks,'rows; mass',mass)
    return True

def slices():
    g=0
    for path in sorted(Path('.').glob('slice_Q*.json')):
        assert check_slice(path)
        g=gcd(g,json.loads(path.read_text())['moment']['0'])
    factors=[]
    rem=g
    for n in range(2,isqrt(g)+1):
        if n*n>rem:break
        if rem%n==0:
            factors.append(n)
            while rem%n==0:rem//=n
    if rem>1:factors.append(rem)
    for p in factors:
        if p>61:
            file=Path(f'slice_p{p}.json')
            assert json.loads(file.read_text())['p']==p and check_slice(file)
    assert not check_slice(Path('slice_Q.json'),mutate=True)
    print('gcd',g,'factors',factors,'mass-mutation detected')
    assert check_slice(Path('slice.json'))

def cyclic():
    for k,m,n in [(2,4,14),(3,3,16)]:
        counts=[0,0]; witness=None
        for mask in range(1<<n):
            A=(0,)+tuple(i+1 for i in range(n) if mask>>i&1)
            # Count directly using complement tests in each semigroup.
            pool=set(A)
            normal=[sum(s-x in pool for x in A) for s in range(m,n+1)]
            wrap=[sum((s-x)%(n+1) in pool for x in A) for s in range(m,n+1)]
            counts[0]+=all(1<=r<=k for r in normal)
            if all(1<=r<=k for r in wrap):
                counts[1]+=1
                if witness is None:
                    c=Counter(x+y for x in A for y in A)
                    assert wrap==[c[s]+c[s+n+1] for s in range(m,n+1)]
                    witness=(A,normal,wrap)
        assert counts[0]==0
        print('ordinary & cyclic',k,m,n,counts,'witness',witness)

def literal_prefix():
    t=4
    words=list(range(1<<t))
    one=[1]*len(words); zero=[0]*len(words)
    ys=[[mask>>i&1 for mask in words] for i in range(t)]
    palette=[('0',zero),('1',one)]+[(f'y{i+1}',v) for i,v in enumerate(ys)]
    palette += [(f'1-y{i+1}',[1-x for x in v]) for i,v in enumerate(ys)]
    # Frozen through 12: x_1..x_4 are the input bits, x_9..x_12 are 1.
    prefix=[one,*ys,*([zero]*4),*([one]*4)]
    for n in range(13,19):
        options=[]
        for name,v in palette:
            X=prefix+[v]
            vals=[Fraction(sum(X[i][w]*X[n-i][w] for i in range(n+1))-1,
                           2*w.bit_count()+1)*2 for w in words]
            diffs=vals.copy()
            for i in range(t):
                for w in words:
                    if w>>i&1:diffs[w]-=diffs[w^(1<<i)]
            if all(not c or w.bit_count()<=1 for w,c in enumerate(diffs)):
                options.append((name,v))
        print('literal extension at',n,[k for k,_ in options])
        if n<18:
            assert len(options)==1 and options[0][0]=='1'
            prefix.append(options[0][1])
        else:assert not options

def profiles():
    for path in sorted(Path('proofs').glob('16_3_3*')):
        header,*rows=path.read_text().splitlines()
        if not header.endswith('primal'):continue
        rows=[tuple(map(int,line.split())) for line in rows]
        freq=Counter(mask.bit_count() for n,mask,c in rows if c)
        print('monomial profile',path,[freq[i] for i in range(max(freq)+1)],
              'max excess',max(mask.bit_length()-n for n,mask,c in rows))

if __name__=='__main__':
    maps()
    slices()
    cyclic()
    literal_prefix()
    profiles()
    for file in ('proofs/14_2_4_19_8_raw.txt','proofs/17_1_11_23_7_raw.txt'):
        raw_lift(file)
