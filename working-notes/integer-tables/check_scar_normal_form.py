"""Enumerate every square one-scar factorization from ordinary alternating radices."""
from collections import Counter
from functools import lru_cache
from itertools import groupby
from math import prod
from pathlib import Path
import csv

from cyclotomic_repair import divisors

@lru_cache(None)
def radix_lists(a,b,owner):
    if a==b==1:
        return ((),)
    out=[]
    for d in divisors((a,b)[owner]):
        if d==1:
            continue
        aa,bb=(a//d,b) if not owner else (a,b//d)
        for suffix in radix_lists(aa,bb,1-owner):
            out.append(((d,owner),)+suffix)
    return tuple(out)

def factors(rad):
    sides=[[0],[0]];stride=1
    for d,j in rad:
        sides[j]=[k+stride*i for i in range(d) for k in sides[j]]
        stride*=d
    return tuple(tuple(s) for s in sides)

def cases(m):
    for owner in range(2):
        for rad in radix_lists(m,m,owner):
            if rad[-1][1]==1:
                yield rad

def count_all(m):
    total=0
    for rad in cases(m):
        L=rad[-1][0]
        w=rad[0][0] if rad[0][1]==1 else 1
        total+=(L-1)*(w*L-2)
    return total

def materialize(m):
    n=m*m
    seen=set()
    for rad in cases(m):
        a,b=factors(rad)
        L=rad[-1][0]; p=n//L
        w=rad[0][0] if rad[0][1]==1 else 1
        t=[f for f in b if f<p]
        assert all((x//w*w in t) == (x in t) for x in range(p))
        for shift in range(1,L):
            for h in range(1,n-shift*p-1):
                if h%p>=w:
                    continue
                d=h+shift*p
                D={h+i*p+s for i in range(shift) for s in t}
                qq=(set(b)-(D-{j+1 for j in D}))|({j+1 for j in D}-D)
                qq=tuple(sorted(qq))
                assert len(qq)==m and qq[-1]==b[-1]
                adds=Counter(x+y for x in a for y in qq)
                assert [adds[i] for i in range(n)]==[1+(i==d)-(i==h) for i in range(n)]
                assert sum(abs(x-y) for x,y in zip(qq,b))==(d-h)//m
                assert (a,qq) not in seen
                seen.add((a,qq))
                rev=tuple(qq[-1]-x for x in reversed(qq))
                assert (a,rev) not in seen
                seen.add((a,rev))
    assert len(seen)==count_all(m)
    return seen

if __name__=='__main__':
    base=Path('../20261130-2228_scout_et/figures/census')
    total=0
    for m in range(4,20):
        got=materialize(m)
        path=base/f'defect_{m}_0_1.csv'
        expected=set()
        with path.open() as source:
            for r in csv.DictReader(source):
                a,b=(tuple(map(int,r[k].split())) for k in ('P','Q'))
                if max(a)>max(b):a,b=b,a
                expected.add((a,b))
        assert got==expected,(m,len(got-expected),len(expected-got))
        total+=len(got)
        print('m',m,'fixed tilings',sum(1 for _ in cases(m)),'all one-scar masks',len(got))
    print('Entire archived census matched:',total)
    for m in (24,30,36,48,60,72,100,120,256):
        print('m',m,'count by formula',count_all(m))
