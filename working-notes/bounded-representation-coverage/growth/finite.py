"""Exact maxima for global ordered caps and independent checks of the bounds."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def reps(points):
    return Counter(a + b for a in points for b in points)


def score(counts, x):
    return sum(counts[n] > 0 for n in range(1, x + 1))


def best_cover(x, cap):
    target = (1 << (x + 1)) - 2
    best, witness = 0, 0

    def extend(start, points, levels):
        nonlocal best, witness
        value = (levels[1] & target).bit_count()
        if value > best:
            best, witness = value, points
        for a in range(start, x + 1):
            if best == x:
                return
            mixed = points << a
            if mixed & levels[cap - 1]:
                continue
            updated = [-1] + [levels[d] | (mixed & levels[max(0, d - 2)])
                              for d in range(1, cap + 1)]
            updated[1] |= 1 << (2 * a)
            extend(a + 1, points | (1 << a), updated)

    extend(0, 0, [-1] + [0] * cap)
    points = [a for a in range(x + 1) if witness >> a & 1]
    counts = reps(points)
    assert max(counts.values(), default=0) <= cap and score(counts, x) == best
    return best, points


def split(points, counts, g):
    colors = {}
    members = set(points)
    for a in points:
        if counts[2 * a] == 2 * g + 1:
            b = next(b for b in colors if 2 * a - b in members)
            colors[a] = 1 - colors[b]
        else:
            colors[a] = 0
    return [3 * a + colors[a] for a in points]


def check_short_differences(points, t):
    prefix = [sum(0 < a <= j * t for a in points) for j in range(t + 1)]
    beta_squared = min(Fraction(prefix[j]**2, j * t) for j in range(1, t + 1))
    harmonic = sum(Fraction(1, j) for j in range(1, t + 1))
    pairs = sum(0 < b - a < t for a, b in combinations(
        [a for a in points if 0 < a <= t*t], 2))
    assert pairs >= beta_squared * t * harmonic / 8 - Fraction(prefix[t], 2)


def small_checks():
    x = 12
    direct = [0] * 9
    tested, saturated = Counter(), Counter()
    for k in range(x + 2):
        for points in combinations(range(x + 1), k):
            for t in (2, 3, 4):
                check_short_differences(points, t)
            counts = reps(points)
            cap = max(counts.values(), default=0)
            covered = score(counts, x)
            size = len(points)
            assert covered <= size * (size + 1) // 2
            if cap:
                assert (score(counts, 2 * x) + int(0 in counts)) * cap >= size**2
            for c in range(max(1, cap), len(direct)):
                direct[c] = max(direct[c], covered)
            for g in range(1, 5):
                if cap > 2 * g + 1:
                    continue
                tested[g] += 1
                saturated[g] += cap == 2 * g + 1
                out = reps(split(points, counts, g))
                assert max(out.values(), default=0) <= 2 * g
                assert {n // 3 for n in out} == set(counts)
    assert direct[1:] == [best_cover(x, c)[0] for c in range(1, 9)]
    print("short differences exact rational checks:", 8192 * 3)
    print("X=12 direct masks=8192; exact optima", direct[1:])
    print("odd lift (g, feasible, saturated)", [(g, tested[g], saturated[g]) for g in tested])


def prefix_check(cap):
    # Only constraints up to n enter at step n; a future endpoint is larger.
    deepest = -1
    witness = ()

    def visit(n, chosen):
        nonlocal deepest, witness
        if n - 1 > deepest:
            deepest, witness = n - 1, tuple(sorted(chosen))
        old = sum(n - a in chosen for a in chosen)
        if 1 <= old <= cap:
            visit(n + 1, chosen)
        if old + 2 <= cap:
            visit(n + 1, chosen | {n})

    visit(1, {0})
    return deepest, witness


if __name__ == "__main__":
    small_checks()
    for c, expected in enumerate((0, 5, 12, 55, 69), 1):
        n, w = prefix_check(c)
        assert n == expected and all(1 <= reps(w)[s] <= c for s in range(n + 1))
        print("prefix", c, n, "global max", max(reps(w).values()), w)
    for x in (16, 24, 32):
        for c in range(1, 9):
            optimum, points = best_cover(x, c)
            print("opt", x, c, optimum, points)
