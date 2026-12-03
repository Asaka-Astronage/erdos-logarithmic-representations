"""Check the weighted difference proof with integer and rational comparisons."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import random

def check(p,U,B,s):
    n=p*p;a=len(B);m=p//2
    du=Counter((x-y)%n for x in U for y in U)
    db=Counter((x-y)%n for x in B for y in B)
    cross=Counter((x+y)%n for x in U for y in B)
    eb=sum(c*c for c in db.values())
    ex=sum(c*(c-1) for c in cross.values())
    assert ex==sum(du[d]*db[d] for d in range(1,n))
    rs=[sum(db[t] for t in range(h,n,p)) for h in range(p)]
    assert rs[0]**2<=p*eb
    miss=[[]]+[[t for t in range(h,n,p) if du[t]==0] for h in range(1,m+1)]
    assert all(len(miss[h])<=h+2*s for h in range(1,m+1))
    f=0
    for h in range(1,m+1):
        f+=rs[h]
        assert (rs[0]+2*f)*((p+h-1)//h)>=a*a
    for H in {1,max(1,p//4),m}:
        wt=[0]+[Fraction(1,max(h,H)) for h in range(1,m+1)]
        S=sum(wt[h]*rs[h] for h in range(1,m+1))
        T=sum(wt[h]**2*len(miss[h]) for h in range(1,m+1))
        assert max(0,S-Fraction(ex,H))**2<=eb*T
    return int(n-len(cross)),ex,eb

def main():
    rng=random.Random(443891)
    for p in (3,5,7,11,17,31):
        cases=0;records=[]
        for c in (1,2):
            U=[x+p*(c*x*x%p) for x in range(p)]
            if p==3:
                Bs=(list(w) for a in range(1,10) for w in combinations(range(9),a))
            else:
                Bs=(rng.sample(range(p*p),rng.choice([p-1,p,p+1])) for _ in range(130))
            for B in Bs:
                s=rng.randrange(1+min(3,p-1))
                u=U if s==0 else rng.sample(U,p-s)
                h,ex,eb=check(p,u,B,s);cases+=1
                if len(B)==p:records.append((h,ex,eb))
        print(json.dumps(dict(p=p,cases=cases,sampled_min_holes=min(t[0] for t in records),
                              maximal_collision_mass=max(t[1] for t in records))))
if __name__=='__main__':main()
