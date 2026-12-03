"""Enumerate deeply separated log-scale supports and compare the all-cut prefix count."""
from math import comb, log
import json

def capped_intervals(depth, J, a=6):
    if depth == 1:
        return [(a**j,a**j+1) for j in range(1,J+1)]
    prior=capped_intervals(depth-1,J-1,a)
    result=[]
    for j in range(1,J+1):
        for x,y in prior:
            if y>a**j:break
            result.append((a**j+x,a**j+y))
    return result
for depth in range(1,6):
    for J in (8,12,16,19):
        bands=capped_intervals(depth,J)
        assert all(b<=c for (_,b),(c,_) in zip(bands,bands[1:]))
        assert len(bands)==comb(J,depth)
        for s in {6**J,6**J+13,2*6**J,5*6**J}:
            amount=sum(max(0,min(y,s)-x) for x,y in bands if x<s)
            assert comb(J-1,depth)<=amount<=comb(J,depth)
        print(json.dumps(dict(test="bounded_peak_bands",depth=depth,J=J,
                              exact_components=len(bands),prior_full=comb(J-1,depth),
                              largest_lo=bands[-1][0])))
