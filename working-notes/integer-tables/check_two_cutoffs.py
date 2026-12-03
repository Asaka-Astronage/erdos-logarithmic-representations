"""Audit turnover and exact common factors at nested efficient prefixes."""
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

def take(S,t):
    return [x for x in S if x<t]

def info(A,B,x):
    A=take(A,x); B=take(B,x)
    covered=len({a+b for a in A for b in B if a+b<x})
    return len(A),len(B),x-covered,len(A)*len(B)-covered

def scan(A,B,X,counts):
    a,b,h,e=info(A,B,X)
    good=[[],[]]
    for Y in range((X+1)//2,X):
        c,d,hy,ey=info(A,B,Y)
        assert (a-c)*(b-d)<=e
        counts['nested comparisons']+=1
        if h==e==hy==ey==0:
            assert a==c or b==d
            v=0 if a==c else 1
            good[v].append(Y)
            counts['exact pairs']+=1
        elif a and b and c and d:
            eta=max((h+e)/X,(hy+ey)/Y)
            if eta<.25*(1-Y/X):
                dx=(a-c)/a; dy=(b-d)/b
                assert min(dx,dy)<=8*eta/(1-Y/X)+1e-9
                counts['small defect comparisons']+=1
    for C,ys in zip((A,B),good):
        if not ys:continue
        k=gcd(X,*ys)
        assert max(take(C,X))<k
        counts['actual exact stars']+=1

if __name__=='__main__':
    rng=Random(12010601)
    counts=Counter()
    for X in (8,9,12,16,18,24,27,32,36,48,54,64,72,90,96):
        n=X; f=2; rad=[]
        while n>1:
            if n%f==0:rad.append(f); n//=f
            else:f+=1
        for _ in range(24):
            rng.shuffle(rad)
            A=[0]; B=[0]; stride=1
            for r in rad:
                side=rng.choice((A,B))
                side[:]=[x+j*stride for x in side for j in range(r)]
                stride*=r
            scan(A,B,X,counts)
            for S in (A,B):
                if len(S)>1:
                    i=rng.randrange(1,len(S)); xx=rng.randrange(X)
                    if xx not in S:S[i]=xx
            scan(A,B,X,counts)
    print('Nested prefixes and exact ordinary factors:',dict(counts))
