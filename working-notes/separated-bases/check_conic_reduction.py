"""Exact finite checks of the arithmetic reductions for nonsingular affine conics."""
from collections import defaultdict
from itertools import product
from math import gcd, isqrt, log2
from random import Random


def prime_powers(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            yield d, e
        d += 1
    if n > 1:
        yield n, 1


def local_stride(a, b, c, p, e):
    if a % p == 0 or (p == 2 and b % 2):
        return p ** e
    discr = (b // 2) ** 2 - a * c if p == 2 else b * b - 4 * a * c
    order = 0
    while order < e and discr % p == 0:
        order += 1
        discr //= p
    return p ** ((e + 1) // 2 if order == e else e - order // 2)


def congruences():
    rng = Random(43066)
    systems = classes = points = 0
    for q in (*range(1,170),256,512,729,900,1024,1575,4096):
        for _ in range(12):
            a, b, c = (rng.randint(-40,40) for j in range(3))
            if not a or gcd(gcd(a,b),gcd(c,q)) != 1:
                continue
            roots = [x for x in range(q) if (a*x*x+b*x+c) % q == 0]
            if not roots:
                continue
            stride = 1
            for p,e in prime_powers(q):
                stride *= local_stride(a,b,c,p,e)
            assert q % stride == 0 and stride*stride % q == 0
            f = stride*stride//q
            reps = {x % stride for x in roots}
            assert len(roots) == len(reps)*(q//stride)
            assert len(reps) <= 4*2**sum(1 for _ in prime_powers(f))
            for r in reps:
                v0 = (a*r*r+b*r+c)//q
                v1 = (a*(r+stride)**2+b*(r+stride)+c)//q
                v2 = (a*(r+2*stride)**2+b*(r+2*stride)+c)//q
                assert v2-2*v1+v0 == 2*a*f
                for t in (-4,-1,1,3):
                    v = a*f*t*t+(v1-v0-a*f)*t+v0
                    u = r+t*stride
                    assert q*v == a*u*u+b*u+c
                    points += 1
            systems += 1
            classes += len(reps)
    return systems,classes,points


def norm_orbits():
    groups = defaultdict(list)
    for d in range(-18,23):
        if d in (0,1) or any(e>1 for p,e in prime_powers(abs(d))):
            continue
        for u,v in product(range(-18,19),repeat=2):
            k=u*u-d*v*v
            if not k or gcd(u,v)!=1:
                continue
            h=abs(k)
            assert gcd(v,h)==1
            r=u*pow(v,-1,h)%h if h>1 else 0
            assert (r*r-d)%h==0
            if gcd(d,h)>1:
                for p,e in prime_powers(h):
                    if d%p==0:
                        assert e==1
            groups[d,k,r].append((u,v))
    ratios = 0
    for (d,k,r),sol in groups.items():
        u,v=sol[0]
        for x,y in sol:
            m=x*u-d*y*v
            n=y*u-x*v
            assert m%k==n%k==0
            m//=k
            n//=k
            assert m*m-d*n*n==1
            assert (m*u+d*n*v,n*u+m*v)==(x,y)
            ratios+=1
    return len(groups),ratios


def square_lifts():
    # On a monotone branch with m different integer parameters, the
    # derivative is bounded at every selected point using a distant point.
    rng=Random(3137)
    branches = checks = 0
    for _ in range(700):
        a=rng.choice([i for i in range(-12,13) if i])
        b,c=rng.randrange(-300,301),rng.randrange(-200,201)
        n=rng.randrange(24,1600)
        for sign in (-1,1):
            ts=[t for t in range(-400,401) if sign*(2*a*t+b)>=0 and 0<=a*t*t+b*t+c<=n]
            ts=[t for t in ts if rng.randrange(3)!=0]
            if len(ts)<2:
                continue
            assert abs(a)*(ts[-1]-ts[0])**2<=n
            for t in ts:
                der=abs(2*a*t+b)
                assert der**2 == 4*a*(a*t*t+b*t+c)+b*b-4*a*c
                assert der <= 2*n/(len(ts)-1)+(abs(a)*n)**.5+1e-8
                checks+=1
            branches+=1
    return branches,checks


if __name__ == '__main__':
    print('primitive congruences with solutions, packets, reconstructed points',*congruences())
    print('primitive norm-root classes, verified integral unit ratios',*norm_orbits())
    print('thinned monotone limbs, exact square lifts and height checks',*square_lifts())
