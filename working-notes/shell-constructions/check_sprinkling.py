"""Exact small-window experiments for sparse balanced sums and the independent label pools."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
import math
import random


def intervals(n,T):
    lo=math.isqrt(n//5)+1
    hi=math.isqrt(n//4)-1
    records=[]
    for k in range(lo,hi+1,12):
        lower=range(k*k,(k+1)**2)
        low=math.isqrt(min(T)-(lower.stop-1))
        high=math.isqrt(max(T)-lower.start)
        records.append((k,lower,range(low,high+1)))
    labels=[u for k,lower,upper in records for u in [k,*upper]]
    assert len(labels)==len(set(labels))
    return records


def family(n,T,hold):
    records=intervals(n,T)
    vals=[]
    for k,lower,high in records:
        choices=0
        for a in lower:
            cnt=Counter(math.isqrt(z-a) for z in T)
            assert set(cnt)<=set(high)
            prob=max(Fraction(w,2*j+1) for j,w in cnt.items())
            choices+=prob
        vals.append(hold**2*choices/len(lower))
    return vals


def enumerate_matchings():
    # Two disjoint pairs of labels, each supplying one uniformly selected integer or nothing.
    blocks=[range(10,13),range(14,17),range(19,22),range(23,26)]
    T={33,35}
    alph=[[None,*row] for row in blocks]
    fail=0
    for a,b,c,d in product(*alph):
        fail+=not any(x is not None and y is not None and x+y in T for x,y in [(a,d),(b,c)])
    parts=[]
    for A,B in ((alph[0],alph[3]),(alph[1],alph[2])):
        parts.append(Fraction(sum(x is None or y is None or x+y not in T for x,y in product(A,B)),len(A)*len(B)))
    assert Fraction(fail,math.prod(map(len,alph)))==math.prod(parts)


def synthetic(n,seed):
    rnd=random.Random(seed)
    f=lambda x:max(1.,math.log(math.log(12+x)))
    R=[]
    for j in range(1,math.isqrt(n)+1):
        a=j*j
        if rnd.random()<math.exp(-.12*math.log(3+a)/f(a)):
            z=rnd.randrange(a,(j+1)**2)
            if z<=n:R.append(z)
    A0={j*j for j in range(math.isqrt(n)+1) if (j.bit_length()//2)%2==0}
    allpoints=sorted(set(R)|A0)
    sums=Counter(x+y for x in allpoints for y in allpoints if x+y<=n)
    S0=Counter(x+y for x in A0 for y in A0 if x+y<=n)
    T=sorted({x+y for x in R for y in R if n//2<=x+y<=n and min(x,y)>=(x+y)//6})
    gaps=[s-r-1 for r,s in zip([n//2-1,*T],[*T,n+1])]
    out={'n':n,'seed':seed,'old':len(A0),'supplement':len(R),'total_peak':max(sums.values()),
         'max_increment':max(c-S0.get(k,0) for k,c in sums.items()),'max_balanced_gap':max(gaps)}
    target=range(n//2,n//2+math.isqrt(n//2),3)
    lower_probs=family(n//2,target,Fraction(1,3))
    out.update(pools=len(lower_probs),pool_expectation=float(sum(lower_probs)))
    if T:
        ts=set(T)
        cmax=int(n**.45)
        out['triple_misses'] = sum(all(k-z not in ts for z in R if z<=cmax) for k in range(3*n//4,n+1))
        out['third_bound']=cmax
    return out


if __name__=='__main__':
    enumerate_matchings()
    for n in (4096,16384,65536,262144):
        for seed in (71,89,227,599):
            print(json.dumps(synthetic(n,seed)),flush=True)
