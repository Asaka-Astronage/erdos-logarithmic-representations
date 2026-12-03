"""Independently check height and prime valuation projections on finite affine branches."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, log
from random import Random
from collections import Counter


def valuations(a):
    out={}
    for sign,value in ((1,a.numerator),(-1,a.denominator)):
        n=abs(value)
        d=2
        while d*d<=n:
            while n%d==0:
                out[d]=out.get(d,0)+sign
                n//=d
            d+=1
        if n>1: out[n]=out.get(n,0)+sign
    return out


def rank(rows):
    rows=[[Fraction(x) for x in row] for row in rows]
    if not rows:return 0
    k=0
    for j in range(len(rows[0])):
        pivot=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if pivot is None:continue
        rows[k],rows[pivot]=rows[pivot],rows[k]
        lead=rows[k][j]
        rows[k]=[x/lead for x in rows[k]]
        for i in range(k+1,len(rows)):
            c=rows[i][j]
            rows[i]=[x-c*y for x,y in zip(rows[i],rows[k])]
        k+=1
    return k


def main():
    rng=Random(20261130)
    total=height_cases=0
    worst=0
    for trial in range(90):
        w=3+trial%6
        gen=[Fraction(rng.randrange(1,60),rng.randrange(1,60)) for _ in range(w)]
        vectors=[valuations(g) for g in gen]
        primes=sorted(set().union(*(v.keys() for v in vectors)))
        coords=[]
        for p in primes:
            test=coords+[p]
            if rank([[v.get(i,0) for i in test] for v in vectors])>len(coords):coords=test
        assert len(coords)<=w
        products={Fraction(1)}
        for g in gen: products|={x*g for x in products}
        H=2**(w+1)
        capped=[g for g in products if max(g.numerator,g.denominator)<=H]
        codes=set()
        for a in capped:
            v=valuations(a)
            code=tuple(v.get(p,0) for p in coords)
            assert code not in codes
            codes.add(code)
            pro=1
            for p,e in zip(coords,code):pro*=p**abs(e)
            assert pro<=H**2
        total+=len(capped)
        worst=max(worst,len(capped))
    for N in (16,31,64):
        for slope in (Fraction(7,4),Fraction(-4,3),Fraction(9,7),Fraction(2,11),Fraction(17,19)):
            for b in range(0,2*N):
                pairs=[(z,int(slope*z+b)) for z in range(N) if (slope*z+b).denominator==1 and 0<=slope*z+b<2*N]
                if len(pairs)<2:continue
                ys=[y for z,y in pairs]
                zs=[z for z,y in pairs]
                counts=Counter(x+y for x in ys for y in ys)
                K=max(counts.values())
                m=len(ys)
                assert abs(slope.numerator)*m*m<=3*K*2*N
                assert slope.denominator*m*m<=3*K*N
                assert K==max(Counter(x+y for x in zs for y in zs).values())
                height_cases+=1
    print('generator lists',90,'height-capped products',total,'max per list',worst,
          'integer branch height tests',height_cases)


if __name__=='__main__':main()
