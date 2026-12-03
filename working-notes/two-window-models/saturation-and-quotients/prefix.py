"""Find and independently certify a fully covered one-sided prefix."""
from collections import Counter
from itertools import combinations
from random import Random


def sample(seed, end=2000):
    rng = Random(seed)
    strength = rng.uniform(.4, 1.5)
    points = [0]
    sums = bytearray(2*end + 1)
    sums[0] = 1
    for n in range(1, end + 1):
        if sums[n] and rng.random() > strength / n**.5:
            continue
        if any(sums[n+x] > 7 for x in points) or sums[2*n] >= 9:
            if not sums[n]:
                return n-1, points
            continue
        for x in points:
            sums[n+x] += 2
        sums[2*n] += 1
        points.append(n)
    return end, points


def inspect(points, end):
    ordered = Counter(x+y for x in points for y in points)
    assert all(ordered[n] for n in range(end+1)) and max(ordered.values()) <= 9
    pair_map = {}
    for x, y in combinations(points, 2):
        pair_map.setdefault(x + y, []).append(y)
    # Inspect only t whose complete second window is inside the covered prefix.
    ts = []
    for t in range(1, end+1):
        cut = t//2+1
        if 4*cut-1 > end or len(pair_map.get(t, [])) != 4:
            continue
        roots = pair_map[t]
        moves = Counter(y-x for x in roots for y in points if x < y < 4*cut)
        ts.append((t, sum(v >= 2 for v in moves.values())))
    return max(ordered.values()), ts


if __name__ == "__main__":
    best = (0, [])
    for seed in range(25000):
        end, points = sample(seed)
        if end <= best[0]:
            continue
        cap, ts = inspect(points, end)
        if len(ts) >= 8 and all(v >= 3 for t, v in ts):
            best = end, points
            winner = seed
    end, points = best
    cap, ts = inspect(points, end)
    print("seed", winner, "end", end, "points", points)
    print("all-integer cap", cap, "four with complete second window", len(ts),
          "D_size_hist", dict(sorted(Counter(v for _,v in ts).items())))
    print("t and size of D inside second-window cutoff", ts)
