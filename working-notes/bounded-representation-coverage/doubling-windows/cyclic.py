"""Cyclic digits, changes of multiplier, and the two integer carry rows."""
from collections import Counter
from itertools import combinations
from math import gcd


def counts(points, m=None):
    if m is None:
        return Counter(x + y for x in points for y in points)
    return Counter((x + y) % m for x in points for y in points)


def digits(p):
    squares = {x*x % p for x in range(p)}
    z = next(x for x in range(1, p) if x not in squares
             and (x + 1) % p and (3*x + 1) % p and (x + 3) % p)
    slopes = (z+1, z*(z+1), 2*z)
    levels = ((-3,-2,-1), (3,6,9), (0,1,3,4))
    m = 8*p*p
    return {(u + p*e + 8*p*(z*u*u % p)) % m
            for z, group in zip(slopes, levels) for e in group for u in range(p)}


def mix_peak(old, digit, m):
    return max(Counter((f+d) % m for f in old for d in digit).values(), default=0)


def cut_after_gap(digit, m):
    a = sorted(digit)
    gap, before = max(((a[(i+1) % len(a)] - x - 1) % m, x)
                      for i, x in enumerate(a))
    result = {(x - before - 1) % m for x in a}
    assert min(result) == gap
    return result


def lift(p, old):
    m = 8*p*p
    d = digits(p)
    cyc = counts(d, m)
    assert len(cyc) == m and max(cyc.values()) <= 32
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        digit = {u*x % m for x in d}
        if mix_peak(old, digit, m) > 2:
            continue
        digit = cut_after_gap(digit, m)
        if min(digit) <= 2*max(old):
            continue
        block = digit | {x+m for x in digit}
        c = counts(block | old)
        assert all(n in c for n in range(m, 3*m))
        cross = Counter(x+y for x in block for y in old)
        assert max(cross.values()) <= 2
        assert max(c.values()) <= max(2*max(cyc.values())+4, max(counts(old).values()))
        print('p', p, 'm', m, 'points', len(d), 'cyclic peak', max(cyc.values()),
              'old', sorted(old), 'u', u, 'first', min(digit), 'cross', max(cross.values()),
              'global peak', max(c.values()), 'complete', (m, 3*m-1), flush=True)
        return
    print('no multiplier and cut for this finite test', p, sorted(old), flush=True)


def exhaustive():
    checked = 0
    for m in range(2, 9):
        for mask in range(1 << (2*m)):
            lo = {d for d in range(m) if (mask >> d) & 1}
            hi = {d for d in range(m) if (mask >> (d+m)) & 1}
            p = lo | {d+m for d in hi}
            b = lo & hi
            k = lo ^ hi
            base = counts(b)
            cyc = counts(b, m)
            double = counts(b | {d+m for d in b})
            r = counts(p)
            for u in range(m):
                assert double[u+m] == 2*base[u]+base[u+m]
                assert double[u+2*m] == base[u]+2*base[u+m]
                assert 3*cyc[u] <= r[u+m]+r[u+2*m]
            holes = sum(n not in r for n in range(m, 2*m))
            assert holes + len(k)*len(p) >= m-len(cyc)
            checked += 1
    print('two-row all-subsets identities:', checked, 'sets; m=2..8', flush=True)


def rotated_check():
    from math import sqrt
    checks = 0
    for m in range(2, 7):
        for mask in range(1 << (2*m)):
            p = {i for i in range(2*m) if (mask >> i) & 1}
            lo = {i for i in p if i < m}
            hi = {i-m for i in p if i >= m}
            rp = counts(p)
            cap = max(rp.values(), default=0)
            if cap > 8:
                continue
            for s in range(1-m, m):
                d = m+s
                base = {i for i in lo if 0 <= i+s < m and i < d and i+s in hi}
                core = base | {i+d for i in base}
                assert core <= p and 3*max(counts(base, d).values(), default=0) <= 2*cap
                edits = len(hi ^ {(i+s) % m for i in lo})
                assert len(p-core) <= edits+4*sqrt(2*cap*abs(s))
                win_holes = sum(n not in rp for n in range(m, 2*m))
                missing = d-len(counts(base, d))
                assert win_holes + len(p-core)*len(p) + max(0,s) >= missing
                checks += 1
    print('signed-rotation intermediate inequalities:', checks, flush=True)


if __name__ == '__main__':
    exhaustive()
    for p in (11, 17, 29, 43, 71):
        lift(p, {1, 3, 4, 8})
    rotated_check()
