"""Verify discrete cyclic primitive norm and ordinary Fourier comparisons under one reflection."""
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction
from cmath import exp
from math import pi,sin
from random import Random


def cdf(a,b):
    n=max(a)+max(b)+1
    mass=len(a)*len(b)
    r=Counter(x+y for x in a for y in b)
    f=[]
    s=0
    for j in range(n):
        s+=n*r[j]-mass
        f.append(s)
    assert f[-1]==0
    norm=n*sum(v*v for v in f)-sum(f)**2
    return norm,Fraction(max(map(abs,f)),n*mass),r


def char(xs,t,n):return sum(exp(2j*pi*t*x/n) for x in xs)/len(xs)

if __name__=='__main__':
    g=[(0,)+tuple(j+1 for j in range(7) if mask>>j&1) for mask in range(128)]
    worst=(0,None)
    count=0
    for p,q in combinations_with_replacement(g,2):
        pp=tuple(p[-1]-j for j in reversed(p))
        a,d,r=cdf(p,q)
        b,e,r1=cdf(pp,q)
        assert a==b
        n=p[-1]+q[-1]+1
        assert e**3<=64*(d+Fraction(1,n))**2
        if d and e/d>worst[0]:worst=(e/d,(p,q,d,e))
        count+=1
    print('all pairs of subsets in [0,7] containing 0',count,'equal centered periodic primitive squared norms')
    print('max reflected/unreflected discrete KS',worst)
    rng=Random(73281)
    emax=0
    for i in range(240):
        n=rng.randrange(3,45)
        m=rng.randrange(1,4*n)
        center=rng.random()*n
        def kernel(x):
            x-=round(x)
            return m+1 if abs(x)<1e-12 else (sin(pi*(m+1)*x)/sin(pi*x))**2/(m+1)
        val=sum(kernel((k-center)/(4*n)) for k in range(4*n))
        emax=max(emax,abs(val-4*n))
    print('240 shifted Fejer grids: max absolute error vs 4N',emax)
