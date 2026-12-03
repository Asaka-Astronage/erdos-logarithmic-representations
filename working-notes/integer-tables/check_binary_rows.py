"""Neutral degrees and the single bridge at a marked binary block."""
from itertools import combinations
from math import gcd
from cyclotomic_repair import divisors,phi

cases=0
for a in range(2,12):
    m=2**a;N=m*m
    for k in range(1,m):
        delta=m*k;g=gcd(N,delta);s=N//(2*g);t=delta//g
        if 2*delta==N:continue
        for even in (True,False):
            ell=abs(s-t) if even else s+t
            assert ell>0 and ell%2==1
            options=[]
            # The two same-parity congruence branches are checked independently.
            for u in set(divisors(N//2-1))|set(divisors(N//2+1)):
                v=2*u
                if u==1:continue
                q=delta%v
                expected=((N%v==2 and ((even and q==u+1) or (not even and q==u-1))) or
                          (N%v==v-2 and ((not even and q==u+1) or (even and q==u-1))))
                if expected:options.append(v)
            assert all(ell%(z//2)==0 for z in options)
            if g>m:
                assert sum(phi(z) for z in options)<=ell<m
            cases+=1
tiles=0
for w in (2,4,8):
    for step in range(1,w+1):
        # Try an arbitrary tile, including disconnected tiles with diameter >w.
        for A in combinations(range(2*w),step):
            if not A or A[0]!=0 or any(v-u>w for u,v in zip(A,A[1:])):continue
            for r in range(w):
                marked=(set(range(w))-{r})|{w+r}
                total=marked|{2*w+i for i in range(w)}
                crossing=[]
                for x in total:
                    T={x+i for i in A}
                    if T<=total and min(T)<2*w<=max(T):
                        crossing.append(T)
                assert all(w+r in T for T in crossing)
                tiles+=1
print('Dyadic parity/order branches',cases,'two-block one-bridge tests',tiles)
from run_cyclotomic_census import surviving_addresses
for a in range(2,9):
    m=2**a
    g=m*m//2
    allowed=surviving_addresses(2*g,g,m)
    bad=0
    degrees=0
    for h in range(2,g-1,2):
        orders={2*u for u in divisors(g-1) if u>1 and h%(2*u)==0}
        orders|={2*u for u in divisors(g+1) if u>1 and (h+1)%(2*u)==u}
        assert set(allowed.get(h,()))=={v for v in orders if phi(v)<=2*g-m}
        deg=1+sum(phi(v) for v in orders)
        degrees+=deg
        bad+=deg>=m
    assert degrees<=3*g*(len(divisors(g-1))+len(divisors(g+1)))
    print('half shift',m,'even addresses',len(range(2,g-1,2)),'outside small-degree test',bad)
