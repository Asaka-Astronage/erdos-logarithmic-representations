"""Verify the external periods, clean subblocks and initial-digit repair tests."""
from collections import Counter
from itertools import combinations
from math import gcd,lcm
from cyclotomic_repair import divisors, possible_external, value_one, vanishes

def oddpart(n):
    while n%2==0:n//=2
    return n

def period(m,delta,h):
    g=gcd(m*m,delta); L=m*m//g; t=delta//g
    if m%2:
        return 3 if m%3==0 else 3*t
    z=L+2*t if h%2 else abs(L-2*t)
    return oddpart(z) if z else 0

def test_orders():
    count=Counter()
    for m in range(4,66):
        n=m*m
        for delta in range(m,n-2,m):
            g=gcd(n,delta); L=n//g; t=delta//g
            for o in possible_external(n):
                if n%o==0:continue
                for h in range(min(o,n-2-delta)):
                    if not vanishes(n,o,h,h+delta):continue
                    q=period(m,delta,h)
                    if q:
                        assert (2*q)%o==0 and q%o!=0
                        count['external orders at compatible classes']+=1
                    if m%2 and m%3==0:
                        assert o==6 and t<L-1
                        count['odd multiples of three']+=1
    print('External periods:',dict(count))

def repeated_two_possible(m,h,external_orders):
    if m%4:
        return False
    odd_m=oddpart(m)
    g=m*m//2
    extra=1
    for order in external_orders:
        extra*=value_one(order//2)
    return abs(2*h+1-g)<odd_m*extra


def test_repeated_root():
    from run_cyclotomic_census import surviving_addresses
    counts=Counter()
    for m in range(4,97,2):
        g=m*m//2
        for h,ext in surviving_addresses(m*m,g,m).items():
            if h%2:
                continue
            w=2*h+1-g
            if m<=16:
                second=sum((i*(i-1)//2)*(-1)**i*(1+(i==h+g)-(i==h)) for i in range(2*g))
                assert (g//2)*w==second
            extra=1
            for o in ext:
                extra*=value_one(o//2)
            assert abs(w)%extra==0
            if m%4==0:
                normal=1
                for o in divisors(g):
                    if o>2 and o%2==0 and (o//2)%2==1:
                        normal*=value_one(o//2)
                assert normal==oddpart(m)**2
            counts[repeated_two_possible(m,h,ext)]+=1
    print('Extra copy of the root -1: admissible or excluded',dict(counts))


def test_intervals():
    checks=0; max_marks=0
    for g in range(2,36):
        for L in range(3,16):
            for t in range(1,L-1):
                if gcd(t,L)!=1:continue
                for h in range(1,g*(L-t)-1):
                    u=h//g
                    i=next(j for j in range(L) if not u<=j<=u+t)
                    marks={b*g for b in range(L) if b!=i}
                    for v in range(t):
                        marks.update((h+v*g,h+v*g+1))
                    assert min(abs(x-i*g) for x in marks)>=g
                    checks+=1; max_marks=max(max_marks,len(marks))
    print('Clean source block placements:',checks,'largest distinct source list',max_marks)

def test_first_digit():
    checks=0
    for length in range(2,11):
        for mask in range(1,1<<length,2):
            P=[x for x in range(length) if mask>>x&1]
            for qmask in range(1,1<<length,2):
                Q=[x for x in range(length) if qmask>>x&1]
                f=Counter(x+y for x in P for y in Q)
                L=next(x for x in range(2*length+1) if f[x]!=1)
                if L<=2*max(P) or len(P)<2:continue
                if 1 in P:
                    b=next(x for x in range(1,length+1) if x not in P)
                    assert all(all((x//b)*b+k in P for k in range(b)) for x in P)
                else:
                    assert gcd(*P)>1
                checks+=1
    print('Clean prefixes containing a whole factor:',checks)

if __name__=="__main__":
    test_orders(); test_intervals(); test_first_digit(); test_repeated_root()
