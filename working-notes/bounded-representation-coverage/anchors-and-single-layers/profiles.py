"""Finite checks of Sidon smoothing, folding into a cyclic table and its sum profile."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import cos, isqrt, pi, sin, sqrt


def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n), k)


def sidon(a):
    return len({x+y for i,x in enumerate(a) for y in a[i:]}) == len(a)*(len(a)+1)//2


def occupancy_checks():
    families = 0
    for m in range(2,7):
        for d in subsets(m):
            if len({(x-y) % m for x in d for y in d if x!=y}) != len(d)*(len(d)-1):
                continue
            for lifts in subsets(2*m):
                if not lifts or not sidon(lifts) or any(x % m not in d for x in lifts):
                    continue
                families += 1
                counts = Counter(x % m for x in lifts)
                pairs = sum(k*(k-1)//2 for k in counts.values())
                assert pairs <= max(lifts)//m
                one = sorted(min(x for x in lifts if x % m == r) for r in counts)
                for n in range(1,2*m):
                    lost = len(lifts)-len(one)
                    num = sum(x+y <= n for i,x in enumerate(lifts) for y in lifts[i:])
                    bound = sum(x+y <= n for i,x in enumerate(d) for y in d[i:])
                    assert num <= bound + lost*len(lifts)
    print('cyclic subfamilies and lifts checked', families)


def smoothing_checks():
    tests = 0
    for a in subsets(8):
        if not sidon(a):
            continue
        for shifts in subsets(6):
            if not shifts:
                continue
            smooth = Counter(x+h for x in a for h in shifts)
            assert sum(x*x for x in smooth.values()) <= len(a)*len(shifts) + len(shifts)*(len(shifts)-1)
            tests += 1
    print('exact convolution bounds tested', tests)


def shared_scale_checks():
    checks = 0
    for a in subsets(9):
        if not sidon(a):
            continue
        for end in (2, 4, 6):
            old = [x for x in a if x <= end]
            new = [x for x in a if x > end]
            for width in (1, 2, 3, 5):
                boxes = [Counter(x+h for x in block for h in range(width)) for block in (old, new)]
                energies = [Fraction(sum(y*y for y in b.values()), width**2) for b in boxes]
                assert energies[0] >= Fraction(len(old)**2, end+width)
                assert sum(energies) <= 1+Fraction(len(a)-1, width)
                checks += 1
    print('two-scale finite energy comparisons', checks)


def sumfree_checks():
    allowed = 0
    for indices in subsets(10):
        cells = set(indices)
        if any(i+j in cells or i+j+1 in cells for i in cells for j in cells):
            continue
        for k in range(11):
            assert 2*sum(i < k for i in indices) <= k
        allowed += 1
    print('sum-free unions of unit cells on [0,10] with prefix bounds', allowed)


def ruzsa(p):
    # CRT solution has the form i + (p-1)t with t = i-g^i mod p.
    g = next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)}) == p-1)
    return sorted(i+(p-1)*((i-pow(g,i,p))%p) for i in range(p-1))


def sharp_examples():
    for p in (13, 29, 67, 251, 1009):
        m = p*(p-1)
        d = ruzsa(p)
        n = isqrt(2*m*m)
        pairs = sum(max(0,bisect_right(d,n-x)-i) for i,x in enumerate(d))
        if p <= 67:
            assert sidon(d)
            assert pairs == len({x+y for x in d for y in d if x+y <= n})
        print('least representatives, p, N, covered incl 0, ratio', p,n,pairs,round(pairs/n,6))


def spectral_constants():
    lo, hi = 0.5, pi/2
    for _ in range(60):
        v = (lo+hi)/2
        if sin(v) < 2*v*cos(v):
            lo = v
        else:
            hi = v
    x = (lo+hi)/2
    rho = 2*sin(x)/sqrt(pi*x)
    print('maximal prefix of first eigenfunction: t, coefficient', 2*x/pi,rho)
    print('flat cyclic threshold', 1-1/sqrt(2), 'spectral threshold',1/pi)
    for n in (16, 32, 64):
        f = [sqrt(2)*cos(pi*(i+.5)/(2*n)) for i in range(n)]
        q = sum(a*b for i,a in enumerate(f) for j,b in enumerate(f) if i+j+1 <= n)/(2*n*n)
        print('midpoint cosine check', n, q)


if __name__ == '__main__':
    occupancy_checks()
    smoothing_checks()
    shared_scale_checks()
    sumfree_checks()
    sharp_examples()
    spectral_constants()
