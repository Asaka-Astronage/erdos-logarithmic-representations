"""Exhaustive ordinary coverage under two levels of the at-most-two-of-four residue tree."""
from collections import Counter
from itertools import combinations,product
from math import isqrt
import argparse,json,os,time


def local(maximal):
    subsets=[c for k in ((2,) if maximal else (1,2)) for c in combinations(range(4),k)]
    if not maximal:yield ()
    for h in subsets:
        for targets in product(subsets,repeat=len(h)):
            yield tuple(sorted(k+4*i for k,z in zip(h,targets) for i in z))


def check(base,maximal):
    n=16*base;mods=[base,4*base,n]
    variants=list(local(maximal))
    tables=[]
    for col in range(base):
        data=[]
        for xs in variants:
            a=tuple(col+base*v for v in xs);b=sum(1<<v for v in a)
            sm=0
            for v in a:sm|=b<<v
            data.append((a,b,sm))
        tables.append(data)
    best=n;opt=0;witness=None;peaks=Counter();stagebest=Counter()
    coverage=Counter()
    for j,groups in enumerate(product(*tables)):
        if j and j%100000==0:
            while os.getloadavg()[0]>18:time.sleep(15)
        xs=tuple(x for a,b,s in groups for x in a)
        b=0;hit=0
        for a,v,s in groups:
            hit|=s
            for x in a:hit|=b<<x
            b|=v
        hs=[q-1-(hit&((1<<q)-2)).bit_count() for q in mods]
        coverage[hs[-1]]+=1
        if hs[-1]>best:continue
        if hs[-1]<best:
            best=hs[-1];opt=0;witness=None;peaks.clear();stagebest.clear()
        pk=max(Counter(x+y for x in xs for y in xs).values(),default=0)
        opt+=1;peaks[pk]+=1;stagebest[tuple(hs)]+=1
        if witness is None or pk<witness[0]:witness=(pk,sorted(xs))
    print(json.dumps(dict(base=base,depth=2,scope='maximal' if maximal else 'all',cases=sum(coverage.values()),
        minimum_holes=best,achievers=opt,ordered_peaks_among_achievers=peaks,
        stage_vector_among_achievers={str(k):v for k,v in stagebest.items()},witness=witness)),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--extra',action='store_true')
    a=p.parse_args()
    if a.extra:
        while os.getloadavg()[0]>18:time.sleep(15)
        check(2,False);check(3,True)
    else:
        check(1,False);check(1,True);check(2,True)
