"""Check primitive-root congruences directly by integer polynomial division."""
from functools import lru_cache
from cyclotomic_repair import divisors,vanishes
from run_cyclotomic_census import surviving_addresses
from integer_census import at_two, candidates, test_group
from math import gcd
from time import time

def divide(f,p):
    v=f[:]
    q=[0]*max(0,(len(v)-len(p)+1))
    for i in range(len(q)-1,-1,-1):
        q[i]=v[i+len(p)-1]
        for j,c in enumerate(p):v[i+j]-=q[i]*c
    return q,v[:len(p)-1]

@lru_cache(None)
def cyclo(t):
    x=[-1]+[0]*(t-1)+[1]
    for d in divisors(t):
        if d==t:continue
        x,rem=divide(x,cyclo(d))
        assert not any(rem)
    return x

checked=0
for t in range(2,34):
    ph=cyclo(t)
    assert at_two(t)==sum(v<<i for i,v in enumerate(ph))
    for n in range(3,17):
        for h in range(1,n-1):
            for d in range(h+1,n-1):
                f=[1]*n;f[h]=0;f[d]=2
                exact=not any(divide(f,ph)[1])
                assert exact==vanishes(n,t,h,d)
                checked+=1
print('Canonical integer polynomial divisions vs Ramanujan character test',checked)

families=0
for n in range(9,43):
    for delta in range(1,n-2):
        need=surviving_addresses(n,delta,2)
        for h in range(1,n-1-delta):
            expected={t for t in range(2,n+3) if n%t and len(cyclo(t))-1<=n-2 and vanishes(n,t,h,h+delta)}
            assert expected==set(need.get(h,()))
            families+=1
print('All admissible exterior orders vs address congruence table',families)

end=time()+50
for a,b,h,d in ((4,5,4,14),(4,7,6,20)):
    delta=d-h;n=a*b;g=gcd(delta,n);need=surviving_addresses(n,delta,b)
    _,cs=candidates(a,b,g,tuple(need[h]),2*delta==n and g%2==0 and h%2==0,end)
    tests,solutions=test_group(a,b,[h],delta,cs,end)
    assert solutions
    print('Positive rectangular control',a,b,h,d,'ordinary solutions',len(solutions),'sample',solutions[0])
