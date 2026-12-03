"""Exact maxima under the global ordered cap, with optional prescribed initial segment."""
from collections import Counter
from itertools import combinations


def recount(points, lo, hi):
    sums = Counter(a + b for a in points for b in points)
    return max(sums.values(), default=0), sum(n in sums for n in range(lo, hi + 1))


def optimum(lo, hi, cap, seed=(), start=0):
    seed = tuple(sorted(seed))
    assert 0 <= lo <= hi and all(0 <= a < start for a in seed)
    counts = Counter(a + b for a in seed for b in seed)
    if max(counts.values(), default=0) > cap:
        return None
    levels = [-1] + [sum(1 << n for n, count in counts.items() if count >= d)
                     for d in range(1, cap + 1)]
    mask = sum(1 << a for a in seed)
    nodes = 0
    first_holes = sum(n not in counts for n in range(lo, min(hi + 1, start)))

    def visit(n, points, levels, budget):
        nonlocal nodes
        nodes += 1
        if n > hi:
            return points
        cross = points << n
        if not points or (cap >= 2 and not (cross & levels[cap - 1])):
            new = [-1] + [levels[d] | (cross & levels[max(0, d - 2)])
                          for d in range(1, cap + 1)]
            new[1] |= 1 << (2 * n)
            missing = int(n >= lo and not ((new[1] >> n) & 1))
            if missing <= budget:
                ans = visit(n + 1, points | (1 << n), new, budget - missing)
                if ans is not None:
                    return ans
        missing = int(n >= lo and not ((levels[1] >> n) & 1))
        if missing <= budget:
            return visit(n + 1, points, levels, budget - missing)
        return None

    for holes in range(first_holes, hi - lo + 2):
        answer = visit(start, mask, levels, holes - first_holes)
        if answer is not None:
            points = tuple(a for a in range(hi + 1) if (1 << a) & answer)
            used, score = recount(points, lo, hi)
            assert used <= cap and score == hi - lo + 1 - holes
            return score, used, nodes, points


def small():
    for hi in range(3, 11):
        for seed, start in [((), 0), ((0, 2), 3)]:
            free = range(start, hi + 1)
            for lo in (1, (hi + 1) // 2):
                best = [-1] * 9
                for k in range(len(free) + 1):
                    for extra in combinations(free, k):
                        peak, score = recount(seed + extra, lo, hi)
                        for cap in range(max(peak, 1), 9):
                            best[cap] = max(best[cap], score)
                for cap in range(1, 9):
                    result = optimum(lo, hi, cap, seed, start)
                    assert (-1 if result is None else result[0]) == best[cap]
    print('independent all-subsets check passed', flush=True)


def row(kind, lo, hi, cap, seed=(), start=0):
    result = optimum(lo, hi, cap, seed, start)
    if result is None:
        print(kind, lo, hi, cap, 'infeasible seed', flush=True)
    else:
        print(kind, lo, hi, cap, *result, flush=True)
    return result


if __name__ == '__main__':
    small()
    old_prefixes = [
        (0, (0,)),
        (5, (0, 1, 3, 5)),
        (12, (0, 1, 2, 5, 8, 11)),
        (55, (0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53)),
        (69, (0, 1, 3, 4, 5, 6, 10, 15, 17, 23, 31, 39, 47, 55, 63)),
    ]
    for cap, (end, points) in enumerate(old_prefixes, 1):
        peak, covered = recount(points, 0, end)
        counts = Counter(a+b for a in points for b in points)
        assert covered == end+1 and max(counts[n] for n in range(end+1)) == cap
        print('known initial interval', end, 'prefix peak', cap, 'global peak', peak, flush=True)
    for cap in range(1, 9):
        for hi in (15, 21):
            row('prefix', 1, hi, cap)
        for x in (8, 13, 19):
            row('window', x, 2*x - 1, cap)
    # The initial segment already covers [5,10), with peak 2.
    seed = (1, 3, 4, 8)
    assert recount(seed, 5, 9) == (2, 5)
    for cap in range(4, 8):
        for x in (18, 27, 41):
            row('old', x, 2*x - 1, cap, seed, 10)
