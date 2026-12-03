"""Exact extrema for |(P+P+[0,w]) intersect [1,X]|, with a global ordered cap."""
from collections import Counter
from itertools import combinations


def histogram(points):
    return Counter(a + b for a in points for b in points)


def independent_score(points, end, width):
    sums = histogram(points)
    value = sum(any(sums[n - d] for d in range(width + 1)) for n in range(1, end + 1))
    return max(sums.values(), default=0), value


def optimum(end, cap, width):
    # Increasing membership order makes the covered status of each n final at step n.
    evaluations = 0
    trailing = (1 << (width + 1)) - 1

    def visit(n, points, levels, allowed):
        nonlocal evaluations
        evaluations += 1
        if n > end:
            return points
        window = trailing << (n - width) if n >= width else (1 << (n + 1)) - 1
        mixed = points << n
        if not points or (cap >= 2 and not (mixed & levels[cap - 1])):
            higher = [-1] + [levels[d] | (mixed & levels[max(0, d - 2)])
                             for d in range(1, cap + 1)]
            higher[1] |= 1 << (2 * n)
            cost = int(n > 0 and not (higher[1] & window))
            if cost <= allowed:
                result = visit(n + 1, points | (1 << n), higher, allowed - cost)
                if result is not None:
                    return result
        cost = int(n > 0 and not (levels[1] & window))
        if cost <= allowed:
            return visit(n + 1, points, levels, allowed - cost)
        return None

    for holes in range(end + 1):
        mask = visit(0, 0, [-1] + [0] * cap, holes)
        if mask is not None:
            witness = [j for j in range(end + 1) if mask & (1 << j)]
            actual_cap, score = independent_score(witness, end, width)
            assert actual_cap <= cap and score == end - holes
            return score, evaluations, witness


def check_small():
    for end in range(1, 11):
        values = {}
        for size in range(end + 2):
            for points in combinations(range(end + 1), size):
                for width in (0, 1, 3):
                    used, score = independent_score(points, end, width)
                    for cap in range(max(1, used), 9):
                        key = cap, width
                        values[key] = max(values.get(key, 0), score)
        for (cap, width), value in values.items():
            assert optimum(end, cap, width)[0] == value
    print("independent all-subsets check: X=1..10, C=1..8, w=0,1,3", flush=True)


if __name__ == "__main__":
    check_small()
    for end in (23, 29, 36, 60, 74):
        for cap in range(1 if end <= 36 else 4, 9):
            for width in (0, 1, 3):
                score, nodes, witness = optimum(end, cap, width)
                print("X", end, "C", cap, "w", width, "covered", score,
                      "nodes", nodes, "P", witness, flush=True)
