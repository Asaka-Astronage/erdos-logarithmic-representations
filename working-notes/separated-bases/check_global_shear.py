"""Verify common upper targets, arbitrary proper submenus, and scaled protected residues."""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
from pathlib import Path
import json
rng=Random(877393)
A=(3,8,-12)
def raw(p,g):
    return {x+p*((g*a*x*x-e)%p) for x in range(p) for a in A for e in range(1+(2*x>=p))}
def signatures(p,count):
    good=[]
    for g in (u*u%p for u in range(1,p)):
        if all((g*a+h*b)%p and (g*a-h*b)%p for h in good for a,b in product(A,repeat=2)):
            good.append(g)
            if len(good)==count:return good
    return good

def validate_lifts(p,mod):
    q=p*p
    pairs=total=0
    for r in range(q):
        obs=set()
        for x in range(q):
            y=(r-x)%q;co=(x+y)//q
            kx,rx=divmod(x,p);ky,ry=divmod(y,p);dr=divmod(r,p)
            assert kx+ky==dr[0]+co*p-(rx+ry)//p
            for h in (0,1): # quotient shift N is immaterial
                want=h-co-kx%mod-ky%mod
                if h==0:obs.add(want)
            pairs+=1
        assert len(obs)<=8
        total+=len(obs)
    return pairs,total

def scaled_check(p):
    q=p*p;gs=signatures(p,8)
    for a,b in combinations(gs,2):assert all((a*c+b*d)%p and (a*c-b*d)%p for c,d in product(A,repeat=2))
    # Generate the exact ordinary masks, and check both the folded legal peaks and the common-origin reflections.
    rows=[raw(p,g) for g in gs[:3]]
    peaks=[];ref=[]
    for i,D in enumerate(rows):
        vals=Counter((x+y)%q for x in D for y in D)
        assert len(vals)==q
        T={(-u)%q for u in D}
        ref.append(sum((-x)%q in T for x in D))
        if i:
            C=Counter((x+y)%q for x in D for y in rows[i-1])
            peaks.append(max(C.values()))
    return gs,peaks,ref

def exact_source():
    # Directly compare small-upper restricted sums with all actual proper-submenu paths.
    p=19;q=p*p;mod=2;G=signatures(p,2)
    p2=43
    signatures_large=signatures(257,8)
    assert len(signatures_large)>=4
    corr=0
    for z in range(80):
        p=13;q=p*p;length=4
        upper=[sorted(rng.sample(range(8*2**j,14*2**j),min(6,6+j))) for j in range(length)]
        lo=[{k:rng.sample(range(q),7) for k in ('R','U')} for j in range(length)]
        n=rng.randrange(8*q,110*q);N,r=divmod(n,q)
        for missing in range(length):
            sequence=[(j,'R' if j<missing else 'U') for j in range(length) if j!=missing]
            inputs=set();witnesses=defaultdict(list);upper_lists={}
            for j,k in sequence:
                upper_lists[j]=set(upper[j])
                for a in lo[j][k]:
                    for u in upper[j]:
                        x=a+q*(u+(a//p)%mod)
                        inputs.add(x);witnesses[x].append((j,a,u))
            true=sum(n-x in inputs for x in inputs)
            allU=set().union(*upper_lists.values())
            pool=set()
            for e,c in product(range(2),repeat=2):
                d=(r//p+e*p-c)%mod
                pool.update([N-e-d,N-e-d-mod])
            decoded=set()
            for u in allU:
                for target in pool:
                    v=target-u
                    if v not in allU:continue
                    for j,k in sequence:
                        if u not in upper_lists[j]:continue
                        for l,w in sequence:
                            if v not in upper_lists[l]:continue
                            for a in lo[j][k]:
                                b=(r-a)%q
                                if b not in lo[l][w]:continue
                                x=a+q*(u+(a//p)%mod);y=b+q*(v+(b//p)%mod)
                                if x+y==n:decoded.add((x,y))
            assert len(decoded)==true;corr+=1
    return corr

def lifting_witness():
    src=Path(__file__).resolve().parent.parent/'20261130-0900_et_exc_r3'/'unique_parent_graphs.jsonl'
    v=next(x for x in map(json.loads,src.read_text().splitlines()) if x['p']==8191)
    x,y=v['edge_witness'];p=v['p'];q=p*p
    D=raw(p,1);a=x+p*(8*x*x%p);b=y+p*(8*y*y%p)
    r=(a+b)%q;opts={tuple(sorted((z,(r-z)%q))) for z in D if (r-z)%q in D}
    assert opts=={tuple(sorted((a,b)))}
    # Check the enumerated full set at the protected residue and its reflection.
    for sign in (1,-1):
        A0={sign*u%q for u in D}
        assert sum((sign*r-z)%q in A0 for z in A0)==2
    return p,x,y,len(D)
if __name__=='__main__':
    for p,m in [(7,2),(11,3),(13,5),(17,8)]:
        n,k=validate_lifts(p,m);print('p,m,all low input pairs,summed number of upper targets',p,m,n,k)
    for p in (43,59,83):
        print('p,allowed square scales,legal peaks,reflected peaks',p,*scaled_check(p))
    print('exact proper-submenu upper reconstructions',exact_source())
    print('previous actual cyclic protected pair rechecked, p,x,y,all parents',*lifting_witness())
