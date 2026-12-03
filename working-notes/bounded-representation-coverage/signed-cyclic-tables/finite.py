"""Maximize ordinary prefix coverage, then count holes in four translated cyclic tables."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def ordinary():
    previous = Path(__file__).resolve().parents[1] / 'doubling-windows' / 'finite.py'
    spec = spec_from_file_location('previous_solver', previous)
    solver = module_from_spec(spec)
    spec.loader.exec_module(solver)
    for n in (10, 17, 28, 37):
        brute = [0]*9
        if n == 10:
            for mask in range(1 << (n+1)):
                points = [i for i in range(n+1) if mask >> i & 1]
                peak, count = solver.recount(points, 1, n)
                for cap in range(max(1, peak), 9):
                    brute[cap] = max(brute[cap], count)
        for cap in range(1, 9):
            score, peak, _, points = solver.optimum(1, n, cap)
            counts = Counter(a+b for a in points for b in points)
            assert max(counts.values()) == peak <= cap
            assert sum(1 <= s <= n for s in counts) == score
            assert n != 10 or brute[cap] == score
            print('prefix', n, cap, score, points)


def four(p, pos, neg):
    m = p*(p-1)
    g = next(i for i in range(2, p) if len({pow(i, j, p) for j in range(p-1)}) == p-1)
    d = [i for i in range(m) if pow(g, i, p) == i % p]
    assert len(d) == p-1
    full = (1 << m)-1
    direct = lambda a: {s % m for s in a}
    plus_shifts = direct(a+b for a in pos for b in pos)
    minus_shifts = direct(a+b for a in neg for b in neg)
    centres = direct(a+b for a in pos for b in neg)
    # One entry stores all sums involving a chosen pair of digit indices.
    def pairmask(value, shifts):
        return sum(1 << ((value+h) % m) for h in shifts)
    positive = [[pairmask(a+b, plus_shifts) for b in d] for a in d]
    negative = [[pairmask(-a-b, minus_shifts) for b in d] for a in d]
    mixed = [[pairmask(a-b, centres) for b in d] for a in d]
    unavailable = 0
    for i in range(len(d)):
        for j in range(i+1):
            unavailable |= positive[i][j] | negative[i][j]
    omega = full ^ unavailable
    # Compute Omega independently from the quadratic discriminants.
    squares = {x*x % p for x in range(p)}
    for n in range(m):
        t, v = pow(g, n, p), n % p
        pos_ok = all(((v-h)**2-4*t*pow(g,-h,p)) % p not in squares for h in plus_shifts)
        neg_ok = all(((v-h)**2-4*pow(g,h-n,p)) % p not in squares for h in minus_shifts)
        assert (omega >> n & 1) == (pos_ok and neg_ok)
    best = [(m+1, None)]*3
    for mask in range(1 << len(d)):
        x = [i for i in range(len(d)) if mask >> i & 1]
        y = [i for i in range(len(d)) if not (mask >> i & 1)]
        hit = 0
        for i in x:
            for j in y:
                hit |= mixed[i][j]
        sums = hit
        for group, table in ((x, positive), (y, negative)):
            for k, i in enumerate(group):
                for j in group[:k+1]:
                    sums |= table[i][j]
        scores = ((full ^ sums).bit_count(), (omega & ~hit).bit_count(), (full ^ hit).bit_count())
        for k, score in enumerate(scores):
            if score < best[k][0]:
                best[k] = score, mask
        if p <= 7 or mask in (0, (1 << len(d))-1):
            check(p, d, pos, neg, mask, sums, omega, hit)
    for k, (score, mask) in enumerate(best):
        actual, actual_hit = check(p, d, pos, neg, mask)
        assert score == ((full ^ actual).bit_count(), (omega & ~actual_hit).bit_count(),
                         (full ^ actual_hit).bit_count())[k]
    print('cyclic', p, pos, neg, 'centres', len(centres), 'omega', omega.bit_count(),
          'all, omega, mixed-only min holes (value, red mask)', best, flush=True)


def check(p, d, pos, neg, mask, expected=None, omega=None, hit=None):
    m = p*(p-1)
    x = [a for i,a in enumerate(d) if mask >> i & 1]
    y = [a for i,a in enumerate(d) if not (mask >> i & 1)]
    points = {(a+h) % m for a in x for h in pos} | {(h-a) % m for a in y for h in neg}
    counts = Counter((a+b) % m for a in points for b in points)
    actual = sum(1 << n for n in counts)
    actual_hit = sum(1 << n for n in {(a-b+i+j) % m for a in x for b in y for i in pos for j in neg})
    assert max(counts.values(), default=0) <= 24
    if expected is not None:
        assert actual == expected and actual_hit == hit and (actual & omega) == (hit & omega)
    return actual, actual_hit


if __name__ == '__main__':
    ordinary()
    for prime in (5, 7, 11, 13, 17):
        four(prime, (0,1), (0,3))
        four(prime, (0,2), (1,7))
