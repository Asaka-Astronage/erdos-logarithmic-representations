"""Compare one-sided and two-sided fractional certificates and adjacent edge composition."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,product
from math import isqrt,cos,pi
from random import Random
import sys
sys.dont_write_bytecode=True
from check_weighted_packing import simplex

def families(S,P,t,restricted=True):
    one=set();two=set()
    mixed=defaultdict(list);self_sum=defaultdict(list)
    for a,b in product(S,P):
        if not restricted or min(a,b)>isqrt(a+b):
            mixed[a+b].append(((1,a),(0,b)))
    for a,b in combinations_with_replacement(sorted(S),2):
        self_sum[a+b].append(frozenset(((1,a),(1,b))))
    for lst in self_sum.values():
        for g in combinations(lst,t):
            edge=frozenset().union(*g);one.add(edge);two.add(edge)
    for lst in mixed.values():
        for g in combinations(lst,t):
            one.add(frozenset(a for a,b in g))
            two.add(frozenset(v for pair in g for v in pair))
    return sorted(one,key=sorted),sorted(two,key=sorted)

def main():
    rng=Random(3547);strict=ties=marked=0
    for i in range(60):
        layers=[sorted(rng.sample(range(3,18),rng.randrange(4,8))) for _ in range(3)]
        deleted=[set() for _ in layers];weighted=[F(0) for _ in layers]
        t=2+i%3
        for j in range(3):
            S=layers[j];P=layers[j-1] if j else []
            one,two=families(S,P,t)
            V=[(1,a) for a in S]+[(0,a) for a in P]
            cap=lambda a:F(1,1+isqrt(a))
            z,opt=simplex(V,two,[cap(a) for side,a in V])
            _,old=simplex(V[:len(S)],one,[cap(a) for a in S])
            assert opt<=old
            strict+=opt<old;ties+=opt==old
            for (side,a),v in zip(V,z):
                if v>=F(1,2*t):
                    deleted[j-(1-side)].add(a);marked+=1
            weighted[j]+=2*t*opt
            if j:weighted[j-1]+=2*t*opt
        S=[set(v)-r for v,r in zip(layers,deleted)]
        for j,now in enumerate(S):
            assert sum((F(1,1+isqrt(a)) for a in deleted[j]),F())<=weighted[j]
            assert max(Counter(a+b for a in now for b in now).values(),default=0)<=2*t-2
            if j:
                counts=Counter(a+b for a in now for b in S[j-1] if min(a,b)>isqrt(a+b))
                assert max(counts.values(),default=0)<t
    # A single old point can intercept arbitrarily many disjoint current-side violations.
    t=3;P=[70,71,72];S=[100*k+a for k in range(1,6) for a in range(3)]
    mixed=defaultdict(list)
    for a,b in product(S,P):mixed[a+b].append((a,b))
    active=[row for row in mixed.values() if len(row)>=t]
    assert len(active)==5 and all(any(b==71 for a,b in row) for row in active)
    assert len(set(a for row in active for a,b in row))==5*t
    # All two-node layers, three interfaces. Failure bounds are checked at uniform marginals.
    bad=checked=0
    for masks in product(range(16),repeat=3):
        reach={0,1};p=0
        for edges in masks:
            dest={b for a in reach for b in range(2) if edges>>(2*a+b)&1}
            failure=F(4-edges.bit_count(),4)
            assert F(len(reach),2)*(1-F(len(dest),2))<=failure
            reach=dest;p=max(p,failure)
        if not reach:
            assert float(p)>=1/(4*cos(pi/5)**2)-1e-12
            bad+=1
        checked+=1
    print('two-sided LPs',strict+ties,'strict reductions',strict,'unchanged',ties,'vertex marks',marked)
    print('old common anchor vs disjoint current witnesses',1,len(active))
    print('three-interface graphs',checked,'no full path',bad)
if __name__=='__main__':main()
