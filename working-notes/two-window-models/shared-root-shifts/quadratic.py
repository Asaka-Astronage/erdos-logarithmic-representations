"""Small finite checks for the marked-parameter argument in NONLINEAR.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def disjoint(q,k):
    # Simultaneous translation puts the first receiver at 0, with no stabilizer.
    hist = Counter()
    witness = None
    best = None
    for ds in combinations(range(q), k):
        for rest in product(range(q),repeat=k-1):
            s=(0,)+rest
            if len(set(s))!=k:
                continue
            f1={(t+d)%q for t,d in zip(s,ds)}
            f2={(t+d*d)%q for t,d in zip(s,ds)}
            if len(f1)!=k or len(f2)!=k:
                continue
            count=sum((t+d)%q in f1 and (t+d*d)%q in f2 for t in s for d in ds)
            assert count>=k
            hist[count]+=1
            if best is None or count<best:
                best=count
                witness=(ds,s)
    print('matching orbits',q,k,'cases',sum(hist.values()),'min/max solutions',
          min(hist),max(hist),'minimizer',witness)


def duplicated_average(q):
    rng=Random(q)
    checks=0
    for _ in range(10):
        coeff=rng.randrange(1,q)
        linear=rng.randrange(q)
        const=rng.randrange(q)
        f=[[rng.choice((-1,0,1)) for _ in range(q)] for _ in range(3)]
        shifts=[(0,u,(coeff*u*u+linear*u+const)%q) for u in range(q)]
        totals=[sum(f[0][s]*f[1][(s+v)%q]*f[2][(s+w)%q] for s in range(q))
                for _,v,w in shifts]
        lhs=sum(a*a for a in totals)
        rhs=0
        for h in range(q):
            derivative=[[v*a[(x+h)%q] for x,v in enumerate(a)] for a in f]
            rhs+=sum(derivative[0][x]*derivative[1][(x+v)%q]*derivative[2][(x+w)%q]
                     for _,v,w in shifts for x in range(q))
        assert lhs==rhs
        # Completing the square gives precisely the same color arguments.
        half=linear*pow(2,-1,q)%q
        for s in range(q):
            for _,u,w in shifts:
                x=coeff*s
                y=coeff*u+half
                assert (x+y-half - coeff*(s+u))%q==0
                assert (x+y*y+coeff*const-half*half-coeff*(s+w))%q==0
        checks+=1
    print('squared identity and change of coordinates',q,checks)


def kernel(q):
    frequencies=(1,3)
    def size(a):
        return min(a%q,-a%q)
    B=[x for x in range(q) if all(size(k*x)<=q//8 for k in frequencies)]
    counts=Counter((a-b)%q for a in B for b in B)
    weight={x:Fraction(q*c,len(B)**2) for x,c in counts.items()}
    assert sum(weight.values())==q
    assert max(weight.values())==Fraction(q,len(B))
    for h in weight:
        assert all(size(k*h)<=2*(q//8) for k in frequencies)
    print('localized kernel',q,'points',len(B),'support',len(weight),
          'maximum',max(weight.values()))


if __name__=='__main__':
    for q,k in ((5,3),(7,3),(7,4),(11,4)):
        disjoint(q,k)
    for q in (7,13,23):
        duplicated_average(q)
    for q in (31,67,127):
        kernel(q)
