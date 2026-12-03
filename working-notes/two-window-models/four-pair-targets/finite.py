"""Find and verify small integer witnesses with unrestricted first-window summands."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


def score(length, high):
    histogram = Counter(a+b for a,b in combinations(high, 2))
    assert max(histogram.values(), default=0) <= 4
    hot = {f for f, count in histogram.items() if count == 4 and 2*length <= f < 4*length}
    shadow = {f-y for f in hot for y in high} - set(high)
    possible = set(range(2*length)) - shadow
    sums = {a+b for a,b in combinations_with_replacement(possible, 2)}
    holes = sorted(set(range(length, 2*length)) - sums)
    return holes, sorted(hot), sorted(possible)


def find(length, trials, seed):
    rng = Random(seed)
    best = ([], [], [])
    best_high = []
    for _ in range(trials):
        choices = list(range(length, 3*length))
        rng.shuffle(choices)
        counts = [0]*(6*length)
        high = []
        for x in choices:
            if all(counts[x+y] < 4 for y in high):
                for y in high:
                    counts[x+y] += 1
                high.append(x)
        result = score(length, high)
        if len(result[0]) > len(best[0]):
            best, best_high = result, sorted(high)
    print('L', length, 'trials', trials, 'max_certified_holes', len(best[0]))
    if best_high:
        holes, hot, possible = best
        print('Y', best_high, 'F', hot, 'T', possible, 'holes', holes)
        # Verify each pair for a certified missing target has an endpoint producing a fifth.
        for s in holes:
            for a in range(s//2+1):
                assert any(x not in best_high and any(x+y in hot for y in best_high)
                           for x in (a,s-a))


if __name__ == '__main__':
    for length in (8, 12, 16, 24, 32, 48):
        find(length, 1500, 20261203)
