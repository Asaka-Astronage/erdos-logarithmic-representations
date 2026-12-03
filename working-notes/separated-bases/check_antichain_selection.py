"""Backward choice of compatible stages and expected antichain weight on small models."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from math import cos,sin,pi,ceil


def main():
    rng=Random(50631);graphs=expected=arc=0
    for size in range(2,7):
        edges=list(combinations(range(size),2))
        masks=range(1<<len(edges)) if size<=5 else [rng.randrange(1<<len(edges)) for _ in range(200)]
        for mask in masks:
            bad={e for i,e in enumerate(edges) if mask>>i&1}
            d=max(sum((i,j) in bad for i in range(j)) for j in range(size))
            live=set(range(size));clique=[]
            while live:
                j=max(live);clique.append(j);live.remove(j)
                live.difference_update({i for i in live if (i,j) in bad})
            assert len(clique)*(d+1)>=size and not any((i,j) in bad for i,j in combinations(sorted(clique),2))
            graphs+=1
    for z in range(40):
        q=[4,8,16,32,64,128]
        S=[set(rng.sample(range(n),rng.randrange(2,min(14,n)+1))) for n in q]
        maps=[(rng.choice(range(1,n,2)),rng.randrange(n)) for n in q[:-1]]
        def ancestor(i,j,a):
            for k in range(j-1,i-1,-1):
                u,b=maps[k];a=(u*a+b)%q[k]
            return a
        m=[F(1+(j%2),4*(j+1)) for j in range(6)]  # arbitrary positive per-point weights.
        overlaps={(i,j):sum(ancestor(i,j,a) in S[i] for a in S[j]) for i,j in combinations(range(6),2)}
        for p in (F(1,3),F(1,2),F(4,5)):
            base=p*sum(w*len(v) for w,v in zip(m,S))
            lower=base-p*p*sum(m[j]*v for (i,j),v in overlaps.items())
            exact=0
            for picked in product(range(2),repeat=6):
                val=sum(m[j] for j in range(6) if picked[j] for a in S[j]
                        if all(ancestor(i,j,a) not in S[i] for i in range(j) if picked[i]))
                exact+=p**sum(picked)*(1-p)**(6-sum(picked))*val
            assert exact>=lower;expected+=1
    for n in (31,48,64,101):
        S=sorted(rng.sample(range(n),n//3));M=len(S)/n**.5
        for ell in (.05,.1,.23,.4):
            d=int(1/ell)
            delta=max(abs(sum(complex(cos(2*pi*k*a/n),sin(2*pi*k*a/n)) for a in S))/n**.5 for k in range(1,d))
            for c in range(n):
                actual=sum((a-c)%n<=ell*n for a in S)/n**.5
                assert actual<=pi*pi/4*(M/d+delta)+1.e-9;arc+=1
    for r in range(1,200):
        for p in range(1,r+1):
            assert sum((F(1,h*h) for h in range(p+1,r+1)),F())<=F(1,p)
    print("compatibility graphs",graphs,"weighted expectation tests",expected,"cyclic arc checks",arc)
    print("inverse-square prefix budgets",199*200//2)
if __name__=="__main__":main()
