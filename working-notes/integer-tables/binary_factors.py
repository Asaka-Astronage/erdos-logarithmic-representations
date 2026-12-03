"""Factor 0/1 sum masks over F2 and verify the surviving integer interval factorizations."""
from collections import Counter
from functools import lru_cache
from itertools import product
import random

_SQUARE=tuple(sum(((b>>j)&1)<<(2*j) for j in range(8)) for b in range(256))
_SQUARE_BYTES=tuple(v.to_bytes(2,'little') for v in _SQUARE)
_SQRT_BYTES=tuple(sum(((b>>(2*j))&1)<<j for j in range(4)) for b in range(256))


def remainder(a,b):
    shift=a.bit_length()-b.bit_length()
    while shift>=0:
        a^=b<<shift
        shift=a.bit_length()-b.bit_length()
    return a


def quotient(a,b):
    u=0
    shift=a.bit_length()-b.bit_length()
    while shift>=0:
        u^=1<<shift
        a^=b<<shift
        shift=a.bit_length()-b.bit_length()
    assert a==0
    return u


def gcd(a,b):
    while b: a,b=b,remainder(a,b)
    return a


def multiply(a,b):
    if a.bit_count()<b.bit_count():a,b=b,a
    v=0
    while b:
        j=b&-b
        v^=a<<(j.bit_length()-1)
        b^=j
    return v


def square(a):
    raw=a.to_bytes((a.bit_length()+7)//8,'little')
    return int.from_bytes(b''.join(_SQUARE_BYTES[b] for b in raw),'little')


def square_root(a):
    raw=a.to_bytes((a.bit_length()+7)//8,'little')
    out=sum(_SQRT_BYTES[b]<<(4*i) for i,b in enumerate(raw))
    assert square(out)==a
    return out


def equal_degree(f,d,rng):
    if f.bit_length()==d+1:return [f]
    while True:
        v=rng.getrandbits(f.bit_length()-1)
        trace=v
        for _ in range(d-1):
            v=remainder(square(v),f)
            trace^=v
        g=gcd(trace,f)
        if 1<g<f:return equal_degree(g,d,rng)+equal_degree(quotient(f,g),d,rng)


def squarefree_factors(f,rng):
    out=[]
    z,d=2,1
    while 2*d<=f.bit_length()-1:
        z=remainder(square(z),f)
        g=gcd(f,z^2)
        if g!=1:
            out.extend(equal_degree(g,d,rng))
            f=quotient(f,g)
            if f==1:return out
            z=remainder(z,f)
        d+=1
    if f!=1:out.append(f)
    return out


def irreducibles(f,rng):
    if f==1:return []
    odd_mask=((1<<(2*((f.bit_length()+1)//2)))-1)//3<<1
    deriv=(f&odd_mask)>>1
    if deriv==0:return 2*irreducibles(square_root(f),rng)
    common=gcd(deriv,f)
    if common!=1:
        return irreducibles(common,rng)+irreducibles(quotient(f,common),rng)
    return squarefree_factors(f,rng)


def powers(f,e):
    vals=[1]
    for _ in range(e):vals.append(multiply(vals[-1],f))
    return vals


def low_divisors(factors, cap):
    # Each monic divisor has a unique vector of multiplicities.
    groups=[powers(f,e) for f,e in sorted(Counter(factors).items(),reverse=True)]
    def recurse(i,current):
        if i==len(groups):
            yield current
            return
        for v in groups[i]:
            if current.bit_length()+v.bit_length()-2>cap:break
            yield from recurse(i+1,multiply(current,v))
    return recurse(0,1)


def points(bits):
    while bits:
        term=bits&-bits
        yield term.bit_length()-1
        bits^=term


def solve_mask(m,h,d):
    n=m*m
    f=((1<<n)-1)^(1<<h)^(1<<d)
    factors=irreducibles(f,random.Random(f))
    prod=1
    for v in factors:prod=multiply(prod,v)
    assert prod==f
    pairs=[]
    tested=0
    for a in low_divisors(factors,(n-1)//2):
        if a.bit_count()!=m:continue
        b=quotient(f,a)
        if b.bit_count()!=m or (a.bit_length()==b.bit_length() and a>b):continue
        tested+=1
        p,q=tuple(points(a)),tuple(points(b))
        counts=Counter(x+y for x in p for y in q)
        if {counts[h],counts[d]}=={0,2}:
            hole,dup=(h,d) if counts[h]==0 else (d,h)
            assert len(counts)==n-1 and counts[dup]==2
            pairs.append((p,q,hole,dup))
    return pairs,len(factors),tested
