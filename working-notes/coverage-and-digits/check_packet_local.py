"""Exact small conditional-subtree and permutation calculations for the local-moment argument."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from random import Random
import json

def permutation_test(n, rng):
    k=min(5,n)
    rows=[[rng.randrange(5) if rng.randrange(4)==0 else 0 for _ in range(n)] for _ in range(n)]
    rows[0][0]+=1
    distribution=Counter({0:1})
    for row in rows:
        nxt=Counter()
        for t,count in distribution.items():
            for x in row:
                nxt[t+x]+=count
        distribution=nxt
    true=[sum(row[j] for row,j in zip(rows,pi)) for pi in permutations(range(n))]
    ratios=[]
    for j in range(1,k+1):
        ind=Fraction(sum(count*t**j for t,count in distribution.items()),n**n)
        perm=Fraction(sum(t**j for t in true),factorial(n))
        factor=Fraction(n**j,prod(range(n-j+1,n+1)))
        assert perm<=factor*ind
        if ind:ratios.append(float(perm/ind))
    return dict(test='integer_moments',labels=n,moments=k,maximum_ratio=max(ratios),maximum_realized=max(true))

def subtree_test(D,rng):
    # Each independent terminal choice replaces a set in its own disjoint horizontal rows.
    q=3
    blocks=[[[i*D+(j*j+s)%D for j in range(min(i+1,3))]
             for s in range(q)] for i in range(q)]
    P=sorted(rng.sample(range(D*D),D*2))
    Pset=set(P)
    targets=list(range(2*D*D))
    matrix=[[[sum(t-v in Pset for v in set(choice)) for t in targets]
              for choice in subtree] for subtree in blocks]
    configurations=list(product(range(q),repeat=q))
    values={choices:[sum(matrix[i][s][j] for i,s in enumerate(choices)) for j in targets]
            for choices in configurations}
    for j in targets:
        direct=Fraction(sum(2**counts[j] for counts in values.values()),len(values))
        conditional=prod(Fraction(sum(2**matrix[i][s][j] for s in range(q)),q) for i in range(q))
        assert direct==conditional
    J=D;cap=3
    change=0;relative=0
    for choices,counts in values.items():
        for i in range(q):
            for s in range(choices[i]+1,q):
                other=choices[:i]+(s,)+choices[i+1:]
                new=values[other]
                delta=set(blocks[i][s])^set(blocks[i][choices[i]])
                for h in range(len(targets)-J+1):
                    total=sum(abs(x-y) for x,y in zip(counts[h:h+J],new[h:h+J]))
                    bound=sum(sum(h<=v+x<h+J for x in P) for v in delta)
                    assert total<=bound
                    diff=abs(sum(2**min(x,cap)-2**min(y,cap) for x,y in zip(counts[h:h+J],new[h:h+J])))
                    assert diff<=2**cap*bound
                    change=max(change,diff)
                    if bound:relative=max(relative,diff/bound)
    return dict(test='conditional_mgf_window',width=D,configurations=len(values),targets=len(targets),
                clipped_cap=cap,max_window_change=change,max_change_over_charged_incidence=relative)

if __name__=='__main__':
    rng=Random(113011)
    for n in range(3,8):print(json.dumps(permutation_test(n,rng)),flush=True)
    for D in (4,7,10):print(json.dumps(subtree_test(D,rng)),flush=True)
