"""Integer enumeration of cyclic sums in CRT coordinates. No symbolic algebra package."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, gcd


def primitive(p):
    for g in range(2, p):
        if len({pow(g, j, p) for j in range(p-1)}) == p-1:
            return g
    raise ValueError(p)


def derangement_fraction(n):
    return sum((Fraction((-1)**i, factorial(i)) for i in range(n+1)), Fraction())


def model(p, records, direct=False):
    g = primitive(p)
    h = p-1
    m = p*h
    digits = set()
    types = set()
    powers = [pow(g, i, p) for i in range(h)]
    for d, c, offset in records:
        assert gcd(d, h) == 1 and c % p != 0
        for i in range(h):
            v = (offset+c*powers[d*i % h]) % p
            # n == i mod p-1 and n == v mod p.
            digits.add(i+h*((i-v) % p))
    for left, right in combinations_with_replacement(sorted(records), 2):
        if left[0]*right[0] < 0:
            high, low = sorted((left, right), key=lambda z: -abs(z[0]))
            d, c, offset = high
            e, f, other = low
            assert d != -e
            a, b = abs(d)//gcd(d,e), abs(e)//gcd(d,e)
            beta = f*pow(pow(c,-1,p), (b*pow(a,-1,h)) % h, p) % p
            types.add((a, b, e, (offset+other) % p, beta))
        else:
            d, c, offset = left
            e, f, other = right
            a, b = abs(d)//gcd(d,e), abs(e)//gcd(d,e)
            beta = f*pow(c, (b*pow(a,-1,h)) % h, p) % p
            types.add((a, -b, e, (offset+other) % p, beta))
    main = Fraction(1)
    for a, b, _, _, _ in types:
        degree = a-b if b < 0 else a
        main *= derangement_fraction(degree)
    distinct = sorted({d for d,c,offset in records})
    reciprocal_sums = [Fraction(1,d)+Fraction(1,e)
                       for d,e in combinations_with_replacement(distinct,2)]
    nonresonant = len(set(reciprocal_sums)) == len(reciprocal_sums)
    # CRT sumset by cyclic shifts of the set of least nonnegative representatives.
    bits = sum(1 << n for n in digits)
    limit = (1 << m)-1
    occupied = 0
    for n in digits:
        occupied |= ((bits << n) & limit) | (bits >> (m-n))
    holes = m-occupied.bit_count()
    if direct:
        counts = Counter((i+j) % m for i in digits for j in digits)
        assert m-len(counts) == holes
        # Independent algebraic images on each fiber, including coincident types.
        for u in range(h):
            t = powers[u]
            values = set()
            for a,b,e,s,beta in types:
                values.update((s+pow(z,a,p)+beta*pow(t,e,p)*pow(z,b,p)) % p
                              for z in range(1,p))
            observed = {v for v in range(p) if (u+h*((u-v)%p)) in counts}
            assert observed == values
    print('p',p,'curves',records,'types',len(types),'holes',holes,'of',m,
          'observed',round(holes/m,6),'main' if nonresonant else 'guaranteed asymptotic lower bound',
          str(main if nonresonant else Fraction(1,3**len(types))), 'direct', direct,flush=True)


if __name__ == '__main__':
    for p in (17,29,53,113,233,383,503):
        for records in ([(1,1,0),(1,2,1)], [(1,1,0),(3,1,0)],
                        [(1,1,0),(3,2,1)], [(1,1,0),(3,2,1),(5,3,4)]):
            model(p, records, p <= 53)
        model(p, [(1,1,0),(-3,2,1)], p <= 53)
        special = pow(5,5,p)*pow(3,-6,p) % p
        assert pow(6,6,p)*pow(5,-5,p)*special % p == 4**3 % p
        model(p, [(3,1,0),(5,1,0),(15,special,0)], p <= 53)
    model(29,[(1,1,0),(1,1,1),(1,1,2)],True)
