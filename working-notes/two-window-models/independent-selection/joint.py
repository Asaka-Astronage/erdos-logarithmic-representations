"""Count replacement low sets for two actual neighboring first-window targets."""
from collections import Counter
from itertools import combinations
from check import sums
from roots import cap_set


def run(n):
    groups = Counter()
    for seed in range(24):
        points, reps = cap_set(n, seed)
        for s in range(n+1, 2*n):
            demands = (s-1, s)
            levels = tuple(reps[t] for t in demands)
            if any(u not in (1, 4) for u in levels):
                continue
            cut = s//2+1
            high = {y for y in points if cut <= y < 4*cut}
            real_low = [{t-y for y in high if t-y in points and 0 <= t-y < cut}
                        for t in demands]
            if tuple(map(len, real_low)) != levels or real_low[0] & real_low[1]:
                continue
            choices = [[{t-y for y in ys} for ys in combinations(
                sorted(y for y in high if y <= t and 0 <= t-y < cut), u)]
                for t, u in zip(demands, levels)]
            hh = sums(high)
            rows = {v: 4-hh[v] for v in range(2*cut, 4*cut) if hh[v] <= 2}
            passed = total = 0
            for x1 in choices[0]:
                for x2 in choices[1]:
                    total += 1
                    if x1 & x2:
                        continue
                    low = x1 | x2
                    ll = sums(low)
                    if any(ll[t] + sum(t-x in high for x in low) != u
                           for t, u in zip(demands, levels)):
                        continue
                    if any(sum(v-x in high for x in low) > capacity for v, capacity in rows.items()):
                        continue
                    passed += 1
                    if seed == 0:
                        actual = sums(high | low)
                        assert all(actual[t] == u for t, u in zip(demands, levels))
                        assert all(actual[v] <= 4 for v in rows)
            assert passed >= 1
            groups[levels, "s"] += 1
            groups[levels, "total"] += total
            groups[levels, "ok"] += passed
    for levels in sorted({levels for levels, field in groups}):
        print(n, levels, *(groups[levels, field] for field in ("s", "total", "ok")))


if __name__ == "__main__":
    for n in (16, 32, 64):
        run(n)
