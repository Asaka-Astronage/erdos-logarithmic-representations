from math import isqrt
from random import Random
from collections import Counter
import json
for N in (4096,16384,65536):
    rng=Random(N)
    w=isqrt(N)
    A=[t*t+rng.randrange(2*t+1) for t in range(isqrt(N//8)+1,isqrt(2*N))]
    for L in (4*w,16*w):
        near=Counter()
        far=Counter()
        for ii,a in enumerate(A):
            for b in A[ii:]:
                if N<=a+b<2*N:
                    counts=near if b//w-a//w<=2 else far
                    counts[(a+b-N)//L]+=1
        assert max(near.values())<=50*(1+L/w)
        print(json.dumps(dict(N=N,L=L,near_pair_max=max(near.values()),far_pair_min=min(far.values()))))
