"""Classify every rectangular prefix of finite ordinary mixed-radix factorizations."""
from bisect import bisect_left
from collections import Counter
from itertools import product
from math import gcd, prod


def tables(radices, owners):
    sets = [[0],[0]]
    stride=1
    for r,owner in zip(radices,owners):
        s=sets[owner]
        sets[owner]=[u+d*stride for d in range(r) for u in s]
        stride*=r
    return sets


def compatible_cuts(radices, owners):
    # Coalesce adjacent positions of one side, starting at the least significant digit.
    runs=[]
    for r,o in zip(radices,owners):
        if runs and runs[-1][1]==o:
            runs[-1]=(r*runs[-1][0],o)
        else:
            runs.append((r,o))
    lower=1
    cuts={prod(radices)}
    for b,_ in runs:
        cuts.update(k*lower for k in range(1,b))
        lower*=b
    return cuts


def inspect(radices, owners, counts):
    n=prod(radices)
    a,b=tables(radices,owners)
    expected=compatible_cuts(radices,owners)
    found=set()
    for x in range(1,n+1):
        i,j=bisect_left(a,x),bisect_left(b,x)
        assert i*j>=x
        counts['integer cutoffs']+=1
        if i*j!=x:
            continue
        found.add(x)
        w=min(a[i-1],b[j-1])
        assert w<=gcd(x,n)
        counts['exact rectangles']+=1
        if w:
            counts['two nontrivial sides']+=1
    assert found==expected, (radices,owners,expected^found)


if __name__=='__main__':
    counts=Counter()
    for level in range(2,6):
        for radices in product(range(2,5),repeat=level):
            if prod(radices)>520:
                continue
            for owners in product(range(2),repeat=level):
                inspect(radices,owners,counts)
                counts['digit tables']+=1
    print('Rectangular cuts and denominator in reduced form:',dict(counts))
    for a,b in ((3,2),(5,2),(7,3),(8,3),(11,4),(17,6)):
        # At exact nested widths b**j and a**j the absolute common unit is 1.
        j=3
        inner=b**j;outer=a**j
        assert gcd(inner,outer)==1
        # The limiting bound can be attained up to one lattice step by inflating the unit.
        u=11
        small=list(range(u))
        large=list(range(0,u*outer,u))
        i=bisect_left(large,u*inner)
        assert len(small)*i==u*inner and min(small[-1],large[i-1])==u-1
        print(f'r={a}/{b}', 'integer denominator',inner,'common unit',u,'inner minor span',u-1)
