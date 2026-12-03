"""Check rank lifting, the unrepeated old residue bound, and logarithmic schedules."""
import json,math,random
from collections import Counter

def example(radix,R):
    from itertools import combinations
    M=radix**2;rng=random.Random(M+57)
    vals=list(range(M));rng.shuffle(vals);low=set()
    for c in vals:
        low.add(c)
        if len({(d+e)%M for d in low for e in low})==M:break
    B=sorted(low)
    # For a small model use the whole upper integer interval. Its balanced
    # decompositions suffice to test the exact integer targets and residue transfer.
    starts=[8]
    while starts[-1]**2<R:starts.append(starts[-1]**2)
    A={c+M*(d+(j%max(1,U//8))) for U in starts for j,c in enumerate(B)
       for d in range(max(1,U//8),min(R,U*U)+1)}
    counts=Counter(x+y for x in A for y in A)
    assert all(counts[n]>0 for n in range(8*M,R*M))
    old=sorted(rng.sample(range(M//2),max(1,radix//2)))
    cross=Counter(x+y for x in A for y in old)
    cap=Counter((x+y)%M for x in low for y in old)
    assert all(v<=cap[n%M] for n,v in cross.items())
    print(json.dumps(dict(test='integer_band',radix=radix,R=R,covered_in_band=(R-8)*M,
                          low_size=len(B),points=len(A),old_points=len(old),mixed_peak=max(cross.values()),
                          low_modular_bound=max(cap.values()))),flush=True)

def schedule(eps,end):
    L=1000.;covered=gap=0;blocks=0;good=0;last=0
    while L<end:
        K=L**eps;w=K*math.log(K);g=L/K
        inc=min(w,end-L);covered+=inc
        good+=max(0,inc-0.5*w)
        gap+=min(g,max(0,end-L-w))
        last=L;L+=w+g;blocks+=1
    assert abs(covered+gap-(end-1000))<1e-5*end
    print(json.dumps(dict(test='log_schedule',eps=eps,end=end,blocks=blocks,
                          band_fraction=covered/(covered+gap),second_half_fraction=good/(covered+gap),
                          last_stationary_fraction=(last**eps)**2*math.log(last**eps)/(last+(last**eps)**2*math.log(last**eps)))),flush=True)

for b,R in [(3,37),(4,52),(5,69),(7,79)]:example(b,R)
for eps in (0.4,0.5,0.6):
    for end in (1e6,1e8):schedule(eps,end)
