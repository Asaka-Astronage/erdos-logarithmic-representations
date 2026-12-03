"""Inspect first clean component of division by odd gaps at a dyadic half-shift."""
from math import gcd
from cyclotomic_repair import divisors,phi

for a in range(2,12):
    m=2**a;g=m*m//2
    bad={}
    for u in divisors(g-1):
        if u>1:
            for h in range(2*u,g-1,2*u):bad.setdefault(h,[]).append(u)
    for u in divisors(g+1):
        if u>1:
            for h in range(u-1,g-1,2*u):bad.setdefault(h,[]).append(u)
    initial=[h for h,us in bad.items() if 1+sum(phi(u) for u in us)>=m]
    remain=[h for h in initial if not(len(bad[h])==1 and len(divisors(bad[h][0]))==2)]
    print('m',m,'after small-degree',len(initial),'after single-prime proof',len(remain))
    if a<=8:
        for h,us in bad.items():
            for u in us:
                if h!=u-1 and h<2*u:raise AssertionError
                f=[1]*(2*u);q=[]
                if h<len(f):f[h]=0
                for j,x in enumerate(f):
                    q.append(x-(q[j-u] if j>=u else 0))
                if h==u-1:
                    assert q==[1]*(u-1)+[0]*u+[1]
                    assert m<=4 or (u-1)%(m//2)
                else:assert q==[1]*u+[0]*u
print('All first two odd-width intervals checked through m=256.')
