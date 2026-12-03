"""Check bounded-overlap frequency conductors, conditional means, and energies of unusual pairing languages."""
from cmath import exp
from collections import Counter
from itertools import product
from math import ceil,log,pi
from random import Random
import json
rng=Random(230581)
for b,d,h in ((2,8,3),(3,6,3),(4,5,2),(2,12,4)):
    N=b**d
    rows=[]
    for t in range(2):
        inds=list(range(1,d+1))
        rng.shuffle(inds)
        rows+=list(zip(inds[::2],inds[1::2]))
    max_overlap=max(Counter(i for row in rows for i in row).values())
    pairs=[]
    for a in range(N):
        if sum(a//b**(i-1)%b==a//b**(j-1)%b for i,j in rows)>=len(rows)*.7:
            pairs.append(a)
    B=rng.sample(pairs,min(80,len(pairs)))
    m=len(B)
    diff=Counter((x-y)%N for x in B for y in B)
    D=sum(c/m**2*log(c*N/m**2) for c in diff.values())
    mx=0
    nonzero=0
    for h1,h2 in product(range(-h,h+1),repeat=2):
        cond=Counter()
        S=0.
        for i,j in rows:
            freq=(h1*(N//b**i)+h2*(N//b**j))%N
            if not freq:continue
            work=freq;c=d
            while work%b==0:
                work//=b;c-=1
            assert any(c<=idx<=c+ceil(log(2*h,b)) for idx in (i,j))
            cond[c]+=1
            S+=abs(sum(exp(2j*pi*(freq*a%N)/N) for a in B)/m)**4
        if cond:
            nonzero+=sum(cond.values())
            mx=max(mx,max(cond.values()))
            assert max(cond.values())<=max_overlap*(1+ceil(log(2*h,b)))
            assert S<=4*max(cond.values())*D+1e-7
    print(json.dumps(dict(test="nonlocal_digit_pairs",base=b,digits=d,harmonics=h,
                          overlap=max_overlap,accepted=len(pairs),selected=m,
                          nonzero_frequencies=nonzero,max_conductor_repeats=mx,
                          cyclic_difference_entropy_defect=D)))
