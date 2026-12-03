"""Exact ordinary interval and Fourier-free discrepancy checks on a carried three-parabola table."""
from collections import Counter
from math import isqrt

def verify(p):
    n=p*p
    b={((x+p*((k*x*x)%p))-h)%n for k in (3,4,6) for x in range(p) for h in (0,p)}
    one=sorted(b)
    cyc=[0]*n
    raw=[0]*(3*n)
    for a in one:
        for v in one:
            cyc[(a+v)%n]+=1
            raw[a+v]+=1
            raw[n+a+v]+=1
    assert raw[n:2*n]==cyc and min(cyc)>=1 and max(cyc)<=128
    mass=len(b)**2
    cdf=acc=0
    for i,val in enumerate(cyc,1):
        acc+=val
        cdf=max(cdf,abs(acc*n-i*mass))
    # Ordinary U=B+{0,M}; r_U at residues counts <= 2 times cyclic multiplicity, as only 2 choices per point.
    ordinary=Counter(a+y for a in one for y in one)
    peak=max(ordinary.get(k,0)+2*ordinary.get(k-n,0)+ordinary.get(k-2*n,0) for k in range(4*n))
    assert peak<=2*max(cyc)
    win=max(sum(1 for x in range(s,s+p) if x%n in b) for s in range(n)) if p<=43 else None
    return len(b),min(cyc),max(cyc),peak,cdf/(n*mass),win

if __name__=='__main__':
    for p in (13,19,29,43,53,59,83,101,107,131,139,149,163,173,179):
        assert pow(2,(p-1)//2,p)==p-1
        print(p,*verify(p),flush=True)
