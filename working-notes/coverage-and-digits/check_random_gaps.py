"""Compare exact and sampled survival of separated witness pairs for the cell thinning."""
from collections import defaultdict
from math import isqrt
from random import Random
import json

for N in (4096, 16384, 65536):
    rng=Random(N)
    points=sorted(t*t+rng.randrange(2*t+1) for t in range(isqrt(2*N)))
    points=[a for a in points if a>=N//8]
    for factor in (1,3):
        width=factor*isqrt(N)
        bins=defaultdict(list)
        for a in points:
            bins[a//width].append(a)
        witnesses={}
        for i,a in enumerate(points):
            for b in points[i+1:]:
                if N<=a+b<2*N and b//width-a//width>=3:
                    witnesses.setdefault(a+b,(a,b))
        expected=sum(1/(9*len(bins[a//width])*len(bins[b//width])) for a,b in witnesses.values())
        trials=200
        total=0
        worst=0
        for k in range(trials):
            priorities=[rng.random() for _ in range(2*N//width+4)]
            chosen=set()
            for cell,B in bins.items():
                if priorities[cell+1]<min(priorities[cell],priorities[cell+2]):
                    chosen.add(rng.choice(B))
            selected=sorted(chosen)
            assert all(b-a>=width for a,b in zip(selected,selected[1:]))
            hits=sum(a in chosen and b in chosen for a,b in witnesses.values())
            total+=hits
            worst=max(worst,hits)
        print(json.dumps(dict(N=N,factor=factor,targets=len(witnesses),trials=trials,
                       exact=round(expected,3),observed=total/trials,maximum=worst)))
