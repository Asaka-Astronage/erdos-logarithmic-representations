"""Finite counterpart of unordered depth choices and post-selection to one point per square cell."""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt, sqrt, log
import json

def low(M):
    B=[]
    todo=set(range(M))
    while todo:
        c=max((x for x in range(M) if x not in B),
              key=lambda x:len(todo&({(x+b)%M for b in B}|{(2*x)%M})))
        B.append(c)
        todo-={(c+b)%M for b in B}
    return sorted(B)

def lift(points, M):
    B=low(M)
    def rankmod(d):
        U=4
        while U*U<=d: U=U*U
        return max(1,U//4)
    return {b+M*(d+i%rankmod(d)) for d in points for i,b in enumerate(B)}

for moduli in ((9,),(25,),(9,25),(16,49),(9,16,25)):
    pts={4}
    for M in moduli:
        old=pts
        pts=lift(old,M)
        assert len(pts)==len(old)*len(low(M))
    per_cell=Counter(isqrt(a) for a in pts)
    picked={}
    for a in sorted(pts):picked.setdefault(isqrt(a),a)
    thinned=set(picked.values())
    sums=Counter(x+y for x in thinned for y in thinned)
    assert len(thinned)*max(per_cell.values())>=len(pts)
    assert len(sums)*max(sums.values())>=len(thinned)**2
    print(json.dumps(dict(test="thinned_depth",moduli=moduli,all_points=len(pts),
                          cell_peak=max(per_cell.values()),after=len(thinned),sum_peak=max(sums.values()),
                          covered=len(sums),harmonic=sum(1/a for a in sums))))
for J in (18,36,72,144,288,576,1000):
    d=max(1,int(log(J)))
    # Each leaf of fixed depth containing J is separated by more than every cell envelope.
    lo=max(1,int(log(32*d)/log(6))+1)
    count=comb(J-lo,d-1)
    assert 6**lo > 16*d
    print(json.dumps(dict(test="separated_log_leaves",J=J,d=d,lower_index=lo,
                          leaf_count=count,normalized_log=log(count)/(log(J)**2))))
