"""Exhaust arbitrary small sets for interval stability and cross-check discrete reflection."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement
from cmath import exp
from math import pi
from random import Random

def raw_distance(s):
    m=len(s)
    return m-max(sum(x<=y<x+m for y in s) for x in s)

def differences(s):
    c=Counter(x-y for x in s for y in s if x>y)
    return c

def subset_cases():
    maxratio=0.;example=None;groups=defaultdict(list)
    for k in range(1<<13):
        s=(0,)+tuple(j+1 for j in range(13) if k>>j&1)
        m=len(s);r=differences(s)
        d=max([0]+[m-u-r[u] for u in range(1,m)])
        h=raw_distance(s)
        assert h<=2*(2*d+1)
        if d and h/d>maxratio:maxratio=h/d;example=s
        groups[(m,tuple(sorted(r.items())))].append(h)
    lo=hi=cnt=0
    for l in groups.values():
        if max(l)>min(l):cnt+=1
        if min(l)>0 and hi*min(l)<max(l)*max(1,lo):hi,lo=max(l),min(l)
    print('ordinary masks',1<<13,'maximum miss/one-sided covariance error',maxratio,example)
    print('distinct covariance classes',len(groups),'unequal optimal interval miss classes',cnt,'largest ratio',hi,lo)

def distribution(s,t):return Counter(x+y for x in s for y in t)
def all_missing(f,n):
    best=n
    for x in f:
        best=min(best,n-sum(x<=y<x+n for y in f))
    return best
def gridded():
    sets=[(0,)+tuple(j+1 for j in range(6) if k>>j&1) for k in range(64)]
    c=0;best=(0,None)
    for p,q in combinations_with_replacement(sets,2):
        f=distribution(p,q);g=distribution(tuple(p[-1]-x for x in p),q)
        a,b=len(p),len(q);n=a*b;h=all_missing(f,n)
        C=sum(x*(x-1) for x in f.values())
        hg=all_missing(g,n)
        assert hg<=40*(C+h) or hg==0
        if C+h and hg/(C+h)>best[0]:best=hg/(C+h),(p,q,h,C,hg)
        c+=1
    print('product pairs',c,'largest reflected misses/(collisions+original misses)',best)
def fejer():
    rng=Random(159331)
    mx=0.
    for _ in range(160):
        n=rng.randrange(5,55);m=rng.randrange(1,n);l=rng.randrange(1,n)
        pts=rng.sample(range(n),m)
        v=0
        for j in range(-l,l+1):
            t=(j+.5)/4
            f=sum(exp(2j*pi*t*x/n) for x in pts)/m
            v+=(1-abs(j)/(l+1))*abs(f)**2
        assert v+1e-10>=(l+1)/m
        mx=max(mx,v*m/(l+1))
    print('shifted-grid diagonal kernel bounds',160,'largest ratio',round(mx,6))
if __name__=='__main__':subset_cases();gridded();fejer()
