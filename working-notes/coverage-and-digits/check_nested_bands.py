"""Lift a partially covering balanced table and recursively count the promised log intervals."""
from collections import Counter
from math import log
from random import Random
import json

def actual(b,R):
    M=b*b;rng=Random(527+b)
    B=[];cand=list(range(M));rng.shuffle(cand)
    for c in cand:
        B.append(c)
        if len({(x+y)%M for x in B for y in B})==M: break
    B.sort()
    D={i for i in range(1,R+1) if 1<=i<=21 or 33<=i<=45 or 67<=i<=85 or 110<=i<=126}
    good={i+j for i in D for j in D if min(i,j)>=0.21*(i+j)}
    levels=[16]
    while levels[-1]**2<R:levels.append(levels[-1]**2)
    A={c+M*(d+j%max(1,U//16)) for U in levels for j,c in enumerate(B)
       for d in D if .105*U<=d<=min(R,U*U)}
    represented={x+y for x in A for y in A if min(x,y)>=.09*(x+y)}
    expected=[];bad=0
    for H in range(16,R):
        if all(y in good for y in range(3*H//4,H+1)):
            expected.extend(range(M*H,M*(H+1)))
        else:bad+=1
    assert set(expected)<=represented
    print(json.dumps(dict(test='partial_balanced_lift',M=M,upper=R,admitted_points=len(A),
                          guaranteed_targets=len(expected),untested_height_rows=bad,
                          actual_balanced_targets=len(represented))),flush=True)

def periods(eps,inner,end):
    # Continuous analog, with early levels started at 16 to expose finite initial losses.
    out=[];u=16.
    while u<end:
        w=u**eps*log(u**eps) if inner is None else u**(eps/inner[0])
        w=min(w,end-u);g=u**(1-eps)
        if inner is None:
            if w>1:out.append((u,u+w))
        else:
            for l,r in inner[1]:
                if l>=w:break
                if r>l+1 and min(r,w)>l+1:out.append((u+l+0.5,u+min(r,w)-0.25))
        u+=w+g
    return out
for b in (3,4,5,7):actual(b,150)
end=1e7;inner=None
for eps in (.5,.4,.3,.24):
    intervals=periods(eps,inner,end)
    assert all(b<=c for (_,b),(c,_) in zip(intervals,intervals[1:]))
    print(json.dumps(dict(test='nested_log_schedule',eps=eps,end=end,intervals=len(intervals),
                          guaranteed_fraction=sum(b-a for a,b in intervals)/end)),flush=True)
    inner=(eps,intervals)
