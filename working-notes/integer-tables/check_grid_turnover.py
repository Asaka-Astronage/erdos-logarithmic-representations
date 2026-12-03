"""Check prefix counts, the Fourier switch inequality, and the critical grid."""
from bisect import bisect_left
from collections import Counter
from cmath import exp
from itertools import product
from math import pi, sin
from random import Random


def bitside(mask, positions):
    table = [0]
    for i in positions:
        if mask >> i & 1:
            table += [u + (1 << i) for u in table]
    return sorted(table)


def uniform_modulus(n, y):
    return abs(sin(pi*n/y))/(n*sin(pi/y))


def inspect(a, b, cutoffs, counts):
    limit = max(cutoffs)
    bits = sum(1 << t for t in b if t < limit)
    covered = 0
    for t in a:
        if t < limit:
            covered |= bits << t
    info = {}
    for n in set(cutoffs):
        c, d = bisect_left(a, n), bisect_left(b, n)
        h = n - (covered & ((1 << n) - 1)).bit_count()
        e = c*d-n+h
        info[n] = c, d, h, e
    for x, y, z in zip(cutoffs, cutoffs[1:], cutoffs[2:]):
        if y > 2*x or z > 2*y:
            continue
        cuts = (x, y, z)
        triples = [info[n] for n in cuts]
        mass = [c*d for c, d, _, _ in triples]
        if min(mass) == 0:
            continue
        growth = []
        for (a0,b0,_,_), (a1,b1,_,e) in zip(triples, triples[1:]):
            assert (a1-a0)*(b1-b0) <= e
            growth.append((1-a0/a1, 1-b0/b1))
        counts['triples'] += 1
        # Label the side changing LESS in each edge, breaking ties arbitrarily.
        i, j = [int(v < u) for u,v in growth]
        if i == j:
            continue
        counts['switches'] += 1
        err = [2*(h+e)/n for n,(_,_,h,e) in zip(cuts,triples)]
        loss = [2*min(v) for v in growth]
        lower = [max(0, uniform_modulus(n,y)-err[k]-loss[l])
                 for n,k,l in ((x,0,0), (z,2,1))]
        assert lower[0]*lower[1] <= err[1] + 1e-12
        # Check the individual transform inequalities, including endpoint atoms.
        transforms = []
        for s in (a, b):
            vals = [exp(2j*pi*t/y) for t in s if t < y]
            transforms.append(abs(sum(vals))/len(vals))
        assert lower[0] <= transforms[i]+1e-12
        assert lower[1] <= transforms[j]+1e-12
        assert transforms[0]*transforms[1] <= err[1]+1e-12
        if min(lower) > 0:
            counts['both positive'] += 1
        if any(lower):
            counts['nonzero tests'] += 1
        if sum(err) < 1e-12:
            counts['exact switches at ratio 2'] += 1
            assert z == 2*y


def main():
    counts = Counter()
    rng = Random(12010608)
    for nbits in range(4,9):
        n = 2**nbits
        for mask in range(1, n-1):
            a = bitside(mask, range(nbits))
            b = bitside(n-1-mask, range(nbits))
            for grid in ([max(1,n//8), n//4,n//2,n],
                         sorted(rng.sample(range(n//4, n+1),5))):
                inspect(a,b,grid,counts)
            t = rng.randrange(1,n)
            if t not in b:
                inspect(a,sorted([*b, t]),sorted(rng.sample(range(n//4,n+1),5)),counts)
    print('Digit tables, independent grids and one-point additions:',dict(counts))
    print('bits, defect above power, outgoing subdoubling gap, maximum three relative errors, ratio')
    for k in (8,12,16,20,24,28,32,36,40):
        y=2**k
        a = 2**((k+1)//2)
        b = 2**(k//2)
        # At t=2**j+1 exactly one extra power of two enters on its assigned side.
        rel_plus = (b if k%2 == 0 else a)/y
        # Powers and the chosen outgoing point are below the first possible lost operand.
        e = 2**(3*k//4)
        z = 2*y-e
        largest = sum(2**j for j in range(k,-1,-2))
        assert z > largest
        x = y//2+1
        aa,bb = 2**(((k-1)+1)//2),2**((k-1)//2)
        older_extra = bb if (k-1)%2 == 0 else aa
        err = max(older_extra/x, 1/y, (e+1)/z)
        assert e/y <= 2*err and err <= 2*e/y
        print(k, round(rel_plus,10), round(e/y,8), round(err,8), round((e/y)/err,5))
    step=7
    cuts=[n for n in (round(1.85**j) for j in range(6,16))]
    for n in cuts:
        a=step; b=(n-1)//step+1
        assert 0 <= a*b-n < step
    print('Finite first factor size 7, consecutive grid defect numerators:',
          [step*((n-1)//step+1)-n+1 for n in cuts])

if __name__ == '__main__':
    main()
