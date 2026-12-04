"""Exhaust all extremizers. Counts are ordered and include 0+0."""
from collections import Counter
from fractions import Fraction
from itertools import product


def longest(a, b):
    # Bit i of mask is the carry out of bit i (majority of a_i,b_i,carry_in).
    mask = ((a + b) ^ a ^ b) >> 1
    length = 0
    while mask:
        mask &= mask << 1
        length += 1
    return length


def extremizers(nmax, cap):
    counts = [0] * (nmax + 1)
    counts[0] = 1
    selected = [0]

    def extend(n):
        if n > nmax:
            yield tuple(selected)
            return
        if counts[n]:
            yield from extend(n + 1)
        sums = []
        for a in selected:
            if a + n > nmax:
                break
            if counts[a + n] + 2 > cap:
                return
            sums.append(a + n)
        if 2 * n <= nmax and counts[2 * n] + 1 > cap:
            return
        for target in sums:
            counts[target] += 2
        if 2 * n <= nmax:
            counts[2 * n] += 1
        selected.append(n)
        yield from extend(n + 1)
        selected.pop()
        if 2 * n <= nmax:
            counts[2 * n] -= 1
        for target in sums:
            counts[target] -= 2

    yield from extend(1)


def profile(A, N, K, s):
    runs = [[] for _ in range(N + 1)]
    for a, b in product(A, repeat=2):
        if a + b <= N:
            runs[a + b].append(longest(a, b))
    assert all(1 <= len(row) <= K for row in runs)
    forced = {i for i, row in enumerate(runs) if min(row) >= s}
    majority = {i for i, row in enumerate(runs) if 2 * sum(v >= s for v in row) > len(row)}
    pairs = sum(sum(v >= s for v in row) for row in runs)
    return Fraction(pairs, sum(map(len, runs))), forced, majority


if __name__ == "__main__":
    for K, N, threshold in [(2, 5, 2), (3, 12, 2), (4, 55, 3), (5, 69, 4)]:
        models = list(extremizers(N, K))
        assert models and next(extremizers(N + 1, K), None) is None
        print(f"K={K} N={N} models={len(models)} higher_models=0")
        for s in sorted({2, threshold, threshold + 1}):
            data = [profile(A, N, K, s) for A in models]
            fraction = [row[0] for row in data]
            forced = [row[1] for row in data]
            majority = [len(row[2]) for row in data]
            print(f"  L>={s} pairs={min(fraction)}..{max(fraction)} "
                  f"forced={min(map(len, forced))}..{max(map(len, forced))} "
                  f"majority={min(majority)}..{max(majority)} "
                  f"all_models={sorted(set.intersection(*forced))}")
        hist = Counter(n for A in models for n in profile(A, N, K, threshold)[1])
        print("  target incidence", sorted(hist.items()))
