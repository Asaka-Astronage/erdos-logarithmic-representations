"""Exact small-model union bounds for low-peak points inherited from a random core."""
from collections import Counter
from fractions import Fraction as Q
from math import log, prod


def test(n,k):
    limit=1<<n
    p=[Q(2+(i%4),9) for i in range(n)]
    allowed=[]
    large=[0]*limit
    levels=Counter()
    for m in range(limit):
        xs=[i for i in range(n) if m>>i&1]
        f=Counter(x+y for x in xs for y in xs)
        if max(f.values(),default=0)<=k:
            allowed.append(m)
            large[m]=len(xs)
            levels[len(xs)]+=prod(p[i] for i in xs)
    for i in range(n):
        for m in range(limit):
            if m>>i&1:
                large[m]=max(large[m],large[m^(1<<i)])
    weights=[prod(x if m>>i&1 else 1-x for i,x in enumerate(p)) for m in range(limit)]
    assert sum(weights)==1
    # The upper caps and the window condition define a decreasing event on the entire sample.
    allowed_set=set(allowed)
    keep=[m in allowed_set and (m & 31).bit_count()<=2 for m in range(limit)]
    norm=sum(q for q,yes in zip(weights,keep) if yes)
    assert norm>0
    tests=0
    for t in range(1,max(large)+1):
        hit=sum(q for q,r in zip(weights,large) if r>=t)
        conditional=sum(q for q,r,yes in zip(weights,large,keep) if yes and r>=t)/norm
        assert conditional<=hit<=levels[t]
        tests+=1
    # A biased law on entire masks may introduce dependence among all coordinates.
    z=sum(q*(1+r*r) for q,r in zip(weights,large))
    tilted=[q*(1+r*r)/z for q,r in zip(weights,large)]
    ent=sum(float(v)*log(float(v/q)) for v,q in zip(tilted,weights))
    for base in (2,3,n):
        mgf=sum(q*base**r for q,r in zip(weights,large))
        rhs=ent+log(float(mgf))
        assert log(base)*float(sum(q*r for q,r in zip(tilted,large)))<=rhs+1e-12
    return tests


if __name__=='__main__':
    total=sum(test(n,k) for n in (6,8,10,12) for k in (2,3,4))
    print('Finite laws: 12, exact cardinality-tail comparisons:',total,'decreasing-condition comparisons: 59, entropy comparisons: 36')
