"""Exact exponents in the induced-link calculation and edges on sparse induced hosts."""
import math
import itertools
from fractions import Fraction
from collections import Counter
import random
import json
from check_rainbow_edges import hypergraph


def powers():
    for k in range(2,201):
        s=Fraction(k-1,2*k-1)
        density=Fraction(1,2)+s
        for j in range(2,2*k+1):
            first=s*(j-1)-k*(1-density)
            pin=(k-j//2)*density-s*(2*k-j)
            if j<=k:
                assert first>=0
                if k>=3:assert first>=Fraction(1,10)
            assert pin>=0
            if j<k:assert pin>=Fraction(1,10)
    return dict(model='rational exponents',max_k=200,nonnegative=True)


def subsets():
    rng=random.Random(187)
    results=[]
    for N,k in ((12,2),(15,2),(15,3),(17,3),(18,4)):
        edges,_=hypergraph(N,k)
        checked=0
        for rep in range(26):
            V={i for i in range(N) if rng.randrange(10)<8}
            m=len(V)
            ed=[e for e in edges if set(e)<=V]
            for j in range(2,2*k+1):
                vals=Counter(u for e in ed for u in itertools.combinations(e,j))
                bound=math.comb(j,2)*math.comb(m,k-(j+1)//2)
                if j<=k:bound+=2*N*math.comb(m,k-j)
                assert max(vals.values(),default=0)<=bound
            for _ in range(8):
                W={i for i in V if rng.randrange(4)}
                assert sum(all(x in W for x in e) for e in ed)>=2*N*math.comb(math.comb(len(W),2)//(2*N),k)
                checked+=1
        results.append(dict(N=N,k=k,induced_vertex_and_child_checks=checked))
    return results


if __name__=='__main__':
    print(json.dumps(powers()))
    for row in subsets():print(json.dumps(row))
