"""Integer-energy audit for moving moduli and changing selected points."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
import json
import random

def data(points,X,moduli,selected):
    points=sorted(points)
    m=len(points)
    sums=Counter(x+y for x in points for y in points)
    diff=Counter(y-x for x in points for y in points if x<y)
    peak=max(sums.values(),default=0)
    energy=sum(v*v for v in sums.values())
    assert m*m+2*sum(v*v for v in diff.values())==energy
    rows=[]
    for q,sub in zip(moduli,selected):
        n=X//q
        d=len({x%q for x in sub})
        w=len(sub)
        coll=sum(diff[t] for t in range(q,X+1,q))
        bound=Fraction(w*w,d)-w if d else 0
        assert 2*coll>=bound
        rows.append((n,coll,bound))
    # Collatz bound on normalized Gram with weights sqrt(n_i).
    upper=max(sum(X//(q*r//gcd(q,r)) for r in moduli)/rows[i][0]
              for i,q in enumerate(moduli))
    sq=sum(float(c*c/n) for n,c,_ in rows)
    assert sq<=upper*(energy-m*m)/2+1e-7
    return peak,energy,max(0,sq)/max(1,(energy-m*m)/2),upper

def main():
    for X,moduli in [(8,[2,3,5,7]),(10,[2,3,6,9]),(13,[3,4,7,11])]:
        cases=0; tight=0; vmax=0
        for mask in range(1,1<<(X+1)):
            pts=[x for x in range(X+1) if mask>>x&1]
            subsets=[[x for x in pts if (x+2*j)%5!=0] for j in range(len(moduli))]
            _,_,ratio,up=data(pts,X,moduli,subsets)
            cases+=1
            vmax=max(vmax,ratio)
            tight+=int(abs(ratio-up)<1e-8)
        print(json.dumps(dict(model='all_subsets',X=X,moduli=moduli,nonempty_sets=cases,
                              max_scored_ratio=vmax,gram_upper=up,attained=tight)),flush=True)
    rng=random.Random(743)
    for X in (173,521,2039):
        for kind,moduli in [('lacunary',[3,7,15,31,63,127]),('nearby_coprime',[23,29,31,37,41,43]),
                            ('shared_divisors',[6,10,15,21,28,42])]:
            vals=[]
            for i in range(45):
                pts=sorted(rng.sample(range(X+1),int(2*isqrt(X))))
                subsets=[sorted(pts,key=lambda x:(x%q,x))[:len(pts)*3//4] for q in moduli]
                vals.append(data(pts,X,moduli,subsets))
            print(json.dumps(dict(model=kind,X=X,instances=len(vals),max_scored_ratio=max(v[2] for v in vals),
                                  gram_upper=vals[-1][3],min_peak=min(v[0] for v in vals))),flush=True)
if __name__=='__main__':main()
