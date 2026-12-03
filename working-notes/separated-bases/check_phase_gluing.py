"""Finite ordinary-integer checks of rephased, approximately matching adjacent interfaces."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt
from random import Random

def spectrum(A):
    return Counter(a+b for a in A for b in A)

def thick(A,d):
    return {a+x for a in A for x in range(-d,d+1)}

def run():
    rng=Random(2026113018)
    intervals=[(4,16),(16,256),(256,65536)]
    verified=lost_pairs=boundary=negative_length=positive_length=0
    exact_intersections=common_after=erasures=rescued=0
    for it in range(96):
        d=it%3
        # Fixed roles at a shared level are placed inside its natural physical block.
        pools=[{2,3}]
        for a,b in intervals:
            pool=set(rng.sample(range(a+1,b-1),min(b-a-2,10+it%10)))
            pools.append(pool)
        local_left=[pools[0]];local_right=pools[1:]
        jumps=[rng.randrange(-1,2),rng.randrange(-9,10)]
        shifts=[0,jumps[0],sum(jumps)]
        for i,h in enumerate(jumps):
            lo,hi=intervals[i]
            prospective={a-h+rng.randint(-d,d) for a in local_right[i] if rng.randrange(5)}
            local_left.append({a for a in prospective if lo<=a<hi})
            if not local_left[-1]:local_left[-1].add(lo+1)
        cores=[set(local_left[0])];removed_l=[];removed_r=[]
        for j,(R,L,h) in enumerate(zip(local_right,local_left[1:],jumps)):
            align={a+h for a in L};core=thick(R,d)&thick(align,d)
            cores.append({a+shifts[j] for a in core})
            absentR={a for a in R if a not in thick(align,d)}
            absentL={a for a in L if a+h not in thick(R,d)}
            removed_r.append(absentR);removed_l.append(absentL)
            exact_intersections+=len(R&L);common_after+=len(R-absentR);erasures+=len(absentR)+len(absentL)
            for a in R-absentR:assert a+shifts[j] in cores[-1]
            for a in L-absentL:assert a+shifts[j+1] in cores[-1]
        cores.append({a+shifts[-1] for a in local_right[-1]})
        full=set().union(*cores)
        ss=spectrum(full)
        for j,(t,u) in enumerate(intervals):
            a,b=local_left[j],local_right[j];raw=a|b;rr=spectrum(raw)
            dr=removed_r[j] if j<len(removed_r) else set()
            dl=removed_l[j-1] if j else set()
            support=cores[j]|cores[j+1]
            rawlift=thick({v+shifts[j] for v in raw},d)
            assert support<=rawlift
            sub=spectrum(support)
            assert max(sub.values(),default=0)<=(2*d+1)**2*max(rr.values(),default=0)
            local=spectrum((a-dl)|(b-dr))
            for n in rr:
                if t<=n<u:
                    verified+=1
                    if local[n]:
                        assert ss[n+2*shifts[j]]
                        if j and any(n-x in b for x in a-dl):rescued+=1
                    elif not ss[n+2*shifts[j]]:
                        lost_pairs+=1
                        assert any(n-v in raw for v in (dl|dr))
        for i,h in enumerate(jumps):
            t=intervals[i][1]
            right=t+2*shifts[i];left=t+2*shifts[i+1]
            assert max(0,left-right)==2*max(0,h)
            boundary+=1;positive_length+=max(0,left-right);negative_length+=max(0,right-left)
        # All representations with both inputs larger than 4*sqrt(n) have adjacent origins.
        for k,A in enumerate(cores):
            for l,B in enumerate(cores[:max(0,k-1)]):
                for a in A:
                    for b in B:
                        assert min(a,b)**2<=16*(a+b)
    print('ordinary represented targets checked',verified,'cross-role survivors',rescued)
    print('raw intersections at identical locations',exact_intersections,'right points retained by shifted matching',common_after)
    print('omitted input incidences',erasures,'lost targets charged to an omitted endpoint',lost_pairs)
    print('boundary joins',boundary,'sum of positive gap lengths',positive_length,'sum of negative overlap lengths',negative_length)
if __name__=='__main__':run()
