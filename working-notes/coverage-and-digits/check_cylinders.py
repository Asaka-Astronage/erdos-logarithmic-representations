"""Verify cylinder exclusions, grouped pair counts and the independent-pair repair bound."""
import itertools,json
from collections import Counter
from random import Random
from math import prod
from check_packet import greedy

def full(S,m):return len({(x+y)%m for x in S for y in S})==m
rng=Random(20261130)
for B,D in ((3,6),(4,8),(4,16),(6,12),(8,16)):
    m=B**2;M=D**2;old=greedy(B,rng);C=greedy(D,rng)
    F={z for z in range(M) if z%m in old}
    # Test every target and both shifts via the fixed group-sum parametrization on the smallest case.
    if D==6:
        avg=0
        rep={ (x+y)%M:(x,y) for x in C for y in C}
        for n in range(M):
            fail=0
            for s0 in range(M):
                x,y=rep[(n-s0)%M]
                for t in range(M):
                    fail+= (x+t)%M in F or (y+s0-t)%M in F
            assert fail<=2*len(F)*M
            avg+=fail
    S=set(); pairs=0
    while not full(S,M) and pairs<100:
        for _ in range(2):
            h=rng.randrange(M);S.update((x+h)%M for x in C if (x+h)%M not in F)
        pairs+=1
    assert full(S,M) and not S&F
    a=D//B;h=max(1,int(a**.5))
    grouped={z+j*m for j in range(h) for z in old}
    L=max(Counter(x+y for x in S for y in grouped).values())
    max_e=0
    for r in range(m):
        e=sum((r-x)%m in old for x in S);max_e=max(max_e,e)
        assert e<=((a*a+1+h-1)//h)*L
    print(json.dumps(dict(B=B,D=D,forbidden=len(F),M=M,pairs_used=pairs,retained=len(S),
        cyclic_full=True,group_copies=h,group_peak=L,eligible_peak=max_e)),flush=True)
