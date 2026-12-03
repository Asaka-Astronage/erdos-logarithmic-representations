"""Exact exclusion of non-repairable reciprocal 0/1 factors of a one-scar interval."""
from functools import lru_cache
from math import gcd,isqrt
from binary_factors import gcd as pgcd,multiply,quotient,remainder,points


@lru_cache(None)
def divisors(n):
    low=[i for i in range(1,isqrt(n)+1) if n%i==0]
    return tuple(low+[n//i for i in reversed(low) if i*i!=n])


@lru_cache(None)
def primes(n):
    return tuple(p for p in divisors(n) if p>=2 and len(divisors(p))==2)


@lru_cache(None)
def phi(n):
    v=n
    for p in primes(n):v-=v//p
    return v


@lru_cache(None)
def moebius(n):
    if any(n%(p*p)==0 for p in primes(n)):return 0
    return (-1)**len(primes(n))


@lru_cache(None)
def ramanujan(n,j):
    g=n//gcd(n,j)
    return moebius(g)*(phi(n)//phi(g))


@lru_cache(None)
def cyclo(n):
    # x^n-1 decomposes into all cyclotomics in characteristic two, with repetitions retained.
    f=(1<<n)|1
    for t in divisors(n):
        if t!=n:f=quotient(f,cyclo(t))
    assert f.bit_length()==phi(n)+1
    return f


def value_one(n):
    ps=primes(n)
    return ps[0] if len(ps)==1 else 1


@lru_cache(None)
def possible_external(n):
    return tuple(sorted({6}|{t for offset in (-2,-1,1,2) for t in divisors(n+offset) if t>=2 and n%t}))


def vanishes(n,t,h,d):
    # At a primitive root use J_n with its signed shortest residue representative.
    m=n%t
    if min(m,t-m)>3:return False
    if 2*m<=t:
        coeff=[(j,1) for j in range(m)]
    else:
        coeff=[(t-j,-1) for j in range(1,t-m+1)]
    coeff.extend(((d%t,1),(h%t,-1)))
    return sum(vi*vj*ramanujan(t,(i-j)%t) for i,vi in coeff for j,vj in coeff)==0


def repairable(p,a,g):
    if p.bit_length()>g:return False
    j=(1<<g)-1
    if remainder(j,p):return False
    t=quotient(j,p)
    return a*t.bit_count()==g


def bad_candidates(a,b,h,d,external=None):
    n=a*b; delta=d-h
    assert 0<h<d<n-1
    g=gcd(n,delta)
    ext=external if external is not None else [t for t in possible_external(n) if n%t and phi(t)<=n-b and vanishes(n,t,h,d)]
    twice=(g%2==0 and delta*2==n and h%2==0)
    if not ext and not twice:return 0,0,[]
    # Third entry marks use of a factor outside J_g.
    specs=[(t,1,False) for t in divisors(g) if t>1]+[(t,1,True) for t in ext]
    if twice:specs.append((2,1,True))
    specs.sort(key=lambda z:(value_one(z[0])==1,-phi(z[0])))
    f=((1<<n)-1)^(1<<h)^(1<<d)
    tested=possible=0
    seen=set()
    failed=[]
    def walk(i,p,weight,bad):
        nonlocal tested,possible
        if i==len(specs):
            if weight!=a or not bad:return
            tested+=1
            if p.bit_count()!=a or p in seen:return
            seen.add(p)
            if remainder(f,p):return
            q=quotient(f,p)
            if q.bit_count()!=b:return
            ps,qs=tuple(points(p)),tuple(points(q))
            # N pairs; parity already forces at least one in all N-2 ordinary good bins.
            if sum(0<=d-x and q>>(d-x)&1 for x in ps)!=2:return
            possible+=1
            if not repairable(p,a,g): failed.append((ps,qs,h,d))
            return
        t,_,external=specs[i];w=value_one(t)
        walk(i+1,p,weight,bad)
        if a%(weight*w)==0 and p.bit_length()-1+phi(t)<=n-b:
            walk(i+1,multiply(p,cyclo(t)),weight*w,bad or external)
    walk(0,1,1,False)
    return tested,possible,failed


if __name__=='__main__':
    for a,b,h,d in ((4,5,4,14),(4,7,6,20),(5,5,5,10),(5,5,5,20),(9,9,13,67)):
        print(a,b,h,d,bad_candidates(a,b,h,d))
