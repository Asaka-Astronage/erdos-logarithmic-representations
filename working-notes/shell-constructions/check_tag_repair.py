"""Check finite colour shifts, injection of large pairs, and forbidden-set smoothing."""
import bisect
import itertools
import json
import math
import random
from collections import Counter,defaultdict


def run(seed):
    rng=random.Random(seed)
    tags=[1,3,9,27,81,243,729,2187]
    m=5003
    assert len({(i+j)%m for i,j in itertools.combinations_with_replacement(tags,2)})==36
    bands=[(5,80),(45,720),(400,6400),(3500,52000)]
    old={rng.randrange(j*j,(j+1)**2) for j in range(1,225)}
    old_rep=Counter(a+b for a in old for b in old)
    images={}
    large_origin=lambda a,n:a>=math.sqrt(n)
    shifts={}
    for j,(u,v) in enumerate(bands):
        for i in range(2):
            shifts[j,i]=rng.randrange(1+u//4)
    for x in old:
        ca=rng.randrange(8)
        j,i=divmod(ca,2)
        u,v=bands[j]
        if u<=x<v:images[m*(x+shifts[j,i])+tags[ca]]=(x,j,i)
    nr=Counter();origins=defaultdict(set)
    allr=Counter()
    for a in images:
        for b in images:
            n=a+b
            allr[n]+=1
            if large_origin(a,n) and large_origin(b,n):
                nr[n]+=1
                origins[n].add(images[a][0]+images[b][0])
    assert all(len(s)==1 for s in origins.values())
    assert all(val<=old_rep[next(iter(origins[n]))] for n,val in nr.items())
    assert max((allr[n]-nr[n] for n in allr), default=0)<=8
    N=360
    bad={x for x in range(2*N) if rng.randrange(5)==0}
    holes=set(range(N,2*N))
    used=[]
    for j in range(9):
        if not holes:break
        candidates=range(N//32+1)
        h=min(candidates,key=lambda x:sum(n-2*x in bad for n in holes))
        holes={n for n in holes if n-2*h in bad}
        used.append((h,len(holes)))
    return dict(seed=seed,images=len(images),tested_sums=len(allr),old_peak=max(old_rep.values()),
                integer_peak=max(allr.values()),small_pair_peak=max(allr[n]-nr[n] for n in allr),
                translations=used)


if __name__=='__main__':
    for s in (618,711,884,1017,1623,5503,6307,9014):
        print(json.dumps(run(s)),flush=True)
