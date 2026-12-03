"""Check the signed mask, private sums, scale isolation and full coverage by skipping a layer."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil
from random import Random
from check_protected_menus import parents


def minimal(raw, m):
    kept=set(raw)
    counts=[0]*m
    for a,b in combinations_with_replacement(sorted(kept),2):
        counts[(a+b)%m]+=1
    assert min(counts)>0
    for a in sorted(kept):
        affected=[(a+b)%m for b in kept]
        if all(counts[n]>1 for n in affected):
            for n in affected:counts[n]-=1
            kept.remove(a)
    assert all(any(counts[(a+b)%m]==1 for b in kept) for a in kept)
    return sorted(kept)


def mask_tests():
    for p,raw in ((3,(0,1,3,4)),(5,(0,1,3,5,6,8,14,18))):
        m=p*p
        B=minimal(raw,m)
        masks=[]
        for v in range(1<<len(B)):
            S=[a for i,a in enumerate(B) if (v>>i)&1]
            holes=m-len({(a+b)%m for a,b in combinations_with_replacement(S,2)})
            assert len(B)-len(S)<=2*holes
            masks.append((v,holes))
        low=min((v&w).bit_count()+2*(a+b)
                for v,a in masks for w,b in masks)
        assert low==len(B)
        print("cyclic modulus, minimal points, subset-pairs, min shared+2*holes",
              m,len(B),len(masks)**2,low)


def span(y, interval):
    return tuple(ceil(y*t) for t in interval)


def scale_tests():
    rng=Random(789123)
    main=F(28,100),F(76,100)
    extra=F(80,100),F(83,100)
    check=F(1),F(26,25)
    self_target=F(58,100),F(150,100)
    cross_target=F(35,100),F(60,100)
    Y0=4**12
    # Two successive groups of four layers use primes near a factor 16 apart.
    masks={p:minimal(parents(p),p*p) for p in (11,179)}
    cyclic={}
    for p,B in masks.items():
        for sign in (1,-1):
            V=sorted(sign*a%(p*p) for a in B)
            witness={}
            for a,b in combinations_with_replacement(V,2):
                witness.setdefault((a+b)%(p*p),(a,b))
            assert len(witness)==p*p
            cyclic[p,sign]=witness
    ntests=0
    for j in range(2,8):
        y=Y0*4**j
        special=j%4 in (0,1)
        which=j if special else j-2
        p=(11,179)[which//4]
        sign=1 if which%4==0 else -1
        for target in (self_target,cross_target):
            J=span(y,main)
            K=J if target==self_target else span(y//16,extra if special else main)
            lo,hi=span(y,target)
            for n in [lo,hi-1]+[rng.randrange(lo,hi) for _ in range(80)]:
                l=max(J[0],n-(K[1]-1));r=min(J[1]-1,n-K[0])
                assert r-l+1>=p*p
                a,b=cyclic[p,sign][n%(p*p)]
                x=l+(a-l)%(p*p)
                assert l<=x<=r and (n-x)%(p*p)==b
                assert K[0]<=n-x<K[1]
                ntests+=1
    assert 4*cross_target[0]<self_target[1] and cross_target[1]>self_target[0]
    assert main[0]*4>check[1] and extra[1]/4+main[1]<check[0]
    assert extra[0]/main[1]>F(26,25) and 4*main[0]/extra[1]>F(26,25)
    print("ordinary covered sums checked across stage boundaries",ntests,
          "minimal cyclic sizes",{p:len(B) for p,B in masks.items()})
    for p,B in masks.items():
        m=p*p; rows={}
        for h in range(1,18):
            if h%p: rows[h]=sum((a+h)%m in setB for setB in (set(B),) for a in B)
        assert max(rows.values())<=144
        print("fixed-difference sample, prime and max count in one period",p,max(rows.values()))


if __name__=="__main__":
    mask_tests()
    scale_tests()
