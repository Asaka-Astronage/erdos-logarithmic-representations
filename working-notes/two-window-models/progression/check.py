"""Finite integer checks for the two-window boundary tests. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def sums(points):
    return Counter(x + y for x, y in combinations(points, 2))


def low_progressions(L):
    low = list(range((L + 1) // 2))
    yield (), 1
    for a in low:
        yield (a,), 1
        for q in range(1, len(low) - a):
            seq = tuple(range(a, len(low), q))
            for m in range(2, len(seq) + 1):
                yield seq[:m], q


def event_check(x, q, y, e1, L, w):
    m = len(x)
    assert 1 <= w < m
    start = x[0]
    interior = sum(L + w*q <= start + v < 2*L - w*q for v in y)
    pairs = 0
    for u, v in combinations(y, 2):
        k, rem = divmod(v-u, q)
        pairs += rem == 0 and (1 <= k <= w or abs(k-m) <= w)
    assert w*interior <= 2*e1 + 2*w*pairs


def census(L):
    """All admissible X and Y, including empty sets and one-point APs."""
    aps = list(low_progressions(L))
    groups = [[0, None, None] for _ in range(3)]
    checks = 0
    for mask in range(1 << (3*L)):
        y = tuple(L+i for i in range(3*L) if mask >> i & 1)
        hh = sums(y)
        if max(hh.values(), default=0) > 4:
            continue
        triple = any(v >= 3 and n < 4*L for n, v in hh.items())
        for x, q in aps:
            # All low-low sums lie below L. Test all mixed and high-high sums.
            total = hh.copy()
            total.update(u+v for u in x for v in y)
            if max(total.values(), default=0) > 4:
                continue
            vals = [total[n] for n in range(L, 4*L)]
            v1, v2 = vals[:L], vals[L:]
            e1, e2 = (sum(k not in (1, 4) for k in v) for v in (v1, v2))
            num = ((2*sum(v1)-4*L)**2 + (sum(v2)-4*L)**2
                   + 8*L*e1 + 4*L*e2)
            for i, eligible in enumerate((True, not triple,
                                          max(hh.values(), default=0) <= 1)):
                if eligible:
                    g = groups[i]
                    g[0] += 1
                    if g[1] is None or num < g[1]:
                        g[1:] = [num, (x, y)]
            for w in range(1, len(x)):
                event_check(x, q, y, e1, L, w)
                checks += 1
    results = []
    for count, cost, (x, y) in groups:
        direct = sums(x+y)
        assert all(v <= 4 for n, v in direct.items() if n >= L)
        d = Fraction(0)
        for a, b in [(L, 2*L), (2*L, 4*L)]:
            vals = [direct[n] for n in range(a, b)]
            mean = Fraction(sum(vals), len(vals))
            bad = Fraction(sum(u not in (1, 4) for u in vals), len(vals))
            d += ((2*mean - 4)**2 + 8*bad)/2
        assert d == Fraction(cost, 2*L**2)
        results.append((count, str(d), x, y))
    print(f'census L={L} models={len(aps)*(1 << (3*L))} events={checks} groups={results}')


def filter_checks():
    # Test the Cauchy inequality for weighted coefficient differences by integers.
    count = 0
    for mask in range(1 << 9):
        z = [i for i in range(9) if mask >> i & 1]
        ordered = Counter(u+v for u in z for v in z)
        if not z:
            assert not ordered
        for q in (1, 2, 5):
            for a, b in ((1, 1), (4, 5)):
                def weighted(diff, end):
                    return sum(diff(n)**2 * a**(2*n) * b**(2*(end-n))
                               for n in range(end+1))
                left = weighted(lambda n: ordered[n] - ordered[n-q], 16+q)
                right = weighted(lambda n: int(n in z)-int(n-q in z), 8+q)
                # Clear b^(2*(16+q))*(1+(a/b)^(2*q)).
                assert left*(b**(2*q)+a**(2*q)) >= right**2
                count += 1
    print(f'weighted inequalities checked={count}')


def b4_block(p):
    M = 4*p
    b = [i*M**3 + (i*i % p)*M**2 + pow(i, 3, p)*M + pow(i, 4, p)
         for i in range(p)]
    y = sorted(u+v for u, v in combinations(b, 2))
    assert len(set(y)) == comb(p, 2)
    assert min(v-u for u, v in zip(y, y[1:])) > M*M//2
    if p <= 19:
        all_four = {sum(t) for t in combinations_with_replacement(b, 4)}
        assert len(all_four) == comb(p+3, 4)
    hh = sums(y)
    hist = Counter(hh.values())
    assert hist == {1: p*comb(p-1, 2), 3: comb(p, 4)}
    # Difference multiplicities and the moving AP intersection bound.
    diffs = Counter(v-u for u, v in combinations(y, 2))
    base = {v-u for u, v in combinations(b, 2)}
    assert all(n == (p-2 if d in base else 1) for d, n in diffs.items())
    checks = 0
    for q in (1, p, M, M*M):
        quotients = sorted(d//q for d in base if d % q == 0)
        for w in (1, 3, p, 2*p):
            for i, k in enumerate(quotients):
                t = sum(j < k+w for j in quotients[i:])
                assert t*t <= 128*w
                checks += 1
    # Exact Hamming distance of the integer and mod-3 self-sum labels under shift 1.
    active = set(hh) | {k+1 for k in hh}
    changed = sum(hh[n] != hh[n-1] for n in active)
    mod_changed = sum((hh[n]-hh[n-1]) % 3 != 0 for n in active)
    print(f'B4 p={p} L={M**4} |Y|={len(y)} gap={min(v-u for u,v in zip(y,y[1:]))} '
          f'U1={hist[1]} U3={hist[3]} change={changed} mod3change={mod_changed} '
          f'APchecks={checks}')
    return y


def three_copies(p=23):
    # Separating tags ensure the order of a quadratic Sidon core and its layer sums can be read off.
    h = 2*p
    z = [16*p*i + i*i % p for i in range(p)]
    y = sorted(v + k*h for v in z for k in range(3))
    u = sums(y)
    assert max(u.values()) == 3
    assert sum(k == 3 for k in u.values()) == comb(p, 2)
    ry = Counter(i+j for i in y for j in y)
    rz = Counter(i+j for i in z for j in z)
    # (1-X)^9/(1+X+X^2)^2 = (1-X)^5 modulo 3.
    coeff = [(-1)**i*comb(5, i) for i in range(6)]
    for n in range(2*max(y)+9*h+1):
        assert (sum(c*ry[n-i*h] for i,c in enumerate(coeff))
                - rz[n]+rz[n-9*h]) % 3 == 0
    print(f'three copies p={p} h={h} |Y|={len(y)} hist={dict(sorted(Counter(u.values()).items()))}')


def seam_check():
    # Choose shifts satisfying the separation proof, for a small two-stage check.
    old = []
    for p in (5, 31):
        M = 4*p
        L = M**4
        b = [i*M**3+(i*i % p)*M**2+pow(i, 3, p)*M+pow(i, 4, p)
             for i in range(p)]
        new = sorted(L+u+v for u, v in combinations(b, 2))
        # Exact verification of the seam, even when the sufficient gap bound is loose.
        own = sums(new)
        mixed = Counter(x+y for x in old for y in new)
        earlier = sums(old)
        assert max(mixed.values(), default=0) <= 1
        assert not (own.keys() & mixed.keys() or earlier.keys() & (own.keys() | mixed.keys()))
        old += new
    total = sums(old)
    assert max(total.values()) == 3
    print('two-stage integer check:', len(old), dict(sorted(Counter(total.values()).items())))


if __name__ == '__main__':
    filter_checks()
    three_copies()
    for prime in (5, 11, 19, 31, 43):
        b4_block(prime)
    seam_check()
    for length in (3, 4, 5):
        census(length)
