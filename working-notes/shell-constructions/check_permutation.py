"""Enumerate permutation lifts and directly verify peaks, incidences and matching moments."""
import json
import math
from collections import Counter
from itertools import permutations
from check_geometry import make
from check_singer import convol, max_window


def transform(p,perm,m):
    return {x+m*((h+y)%m) for x,h in zip(p,perm) for y in p}


def expected_edges(p,m,s):
    groups={}
    for x in s:
        groups.setdefault(x%m,[]).append(x//m)
    total=[]
    for a in range(m):
        records=[]
        for x in p:
            r=(a-x)%m
            carry=(x+r)//m
            records.extend((x,(t+carry)%m) for t in groups.get(r,()))
        total.append(records)
    assert sum(map(len,total))==len(p)*len(s)
    candidate=min(range(m),key=lambda j:abs(len(total[j])-len(s)*len(p)/m))
    records=total[candidate]
    left=Counter(x for x,t in records)
    collisions=0
    information=[]
    for v in range(m):
        weighted=Counter((x,h) for x,t in records for h in p if (v-t-h)%m in p)
        collisions+=sum(k*(k-1) for k in weighted.values())
        deg=Counter(h for x,h in weighted)
        information.append((len(weighted),sum(k*k for k in deg.values())))
    # Each distinct pair of y in one low fibre has at most one delay for each h.
    assert collisions<=len(p)*sum(k*(k-1) for k in left.values())
    return candidate,information


def check(q,degree):
    m,raw,_,_=make(q,degree,301130)
    p=sorted(raw)
    big=m*m
    power=math.floor(math.log2(m-1))
    _,s,_,_=make(2,power,301130)
    assert max(s)<big and len(s)==2**power+1
    aligned=transform(p,p,m)
    a,stats=expected_edges(p,m,s)
    outcomes=Counter()
    match_test=Counter()
    for perm in permutations(p):
        d=transform(p,perm,m)
        assert len(d)==len(p)**2 and max_window(d,m,big)<=4
        assert max(convol(d,d,big))<=4
        assert max(convol(d,aligned,big))<=4
        ds=convol(d,s,big)
        fixed=max(ds[a::m])
        outcomes[max(ds)]+=1
        match_test[fixed]+=1
    return dict(q=q**degree,modulus=m,horizon=big,old_points=len(p)**2,new_points=len(s),
                permutation_count=math.factorial(len(p)),low=a,
                min_simple_edges=min(x for x,y in stats),max_simple_edges=max(x for x,y in stats),
                aligned_cap=4,transverse_peaks=outcomes,fixed_low_peaks=match_test)


if __name__=='__main__':
    for p,d in ((2,1),(3,1),(2,2),(5,1)):
        print(json.dumps(check(p,d)),flush=True)
