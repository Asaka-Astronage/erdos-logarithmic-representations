"""Exhaust deletion of larger endpoints of offending sums and mixed eligible endpoints."""
import itertools
import json
import math
import random
from collections import Counter


def checked(C,R,k,lam):
    R=set(R)-C
    reps={}
    for a,b in itertools.combinations(sorted(R),2):
        reps.setdefault(a+b,[]).append((b,))
    for x in R:
        for c in C:
            n=x+c
            if x>=n**lam:
                reps.setdefault(n,[]).append((x,))
    marked=set()
    bad=0
    for n,pairs in reps.items():
        if len(pairs)>=k:
            bad+=1
            marked.update(z[0] for z in pairs)
    final=R-marked
    out=Counter(a+b for a,b in itertools.combinations(final,2))
    for x in final:
        for c in C:
            if x>=(x+c)**lam:
                out[x+c]+=1
    assert max(out.values(),default=0)<k
    assert len(marked)<=sum(len(pairs) for pairs in reps.values() if len(pairs)>=k)
    return bad,len(marked),len(final)


def exhaust():
    Rsets=[(1,2),(4,5),(9,11),(16,18),(25,28),(36,39)]
    C={3,7,13,20,30,42}
    vals=Counter()
    for items in itertools.product(*[(None,)+B for B in Rsets]):
        for k in (2,3):
            bad,marked,remained=checked(C,{x for x in items if x is not None},k,.76)
            vals[k]+=1
    return dict(model='all cell choices',cases=dict(vals))


def simulate(n,p,k,seed):
    rng=random.Random(seed);R=set()
    for j in range(1,math.isqrt(n)):
        if rng.random()<p:R.add(rng.randrange(j*j,(j+1)**2))
    C={i*i+i//3 for i in range(1,math.isqrt(n)+1)}
    return dict(N=n,k=k,before=len(R),pure=checked(set(),R,k,.75),mixed=checked(C,R,k,.75))


if __name__=='__main__':
    print(json.dumps(exhaust()))
    for j in range(6):
        print(json.dumps(simulate(16384*(1+j//3),.75,2+j%3,133+j)))
