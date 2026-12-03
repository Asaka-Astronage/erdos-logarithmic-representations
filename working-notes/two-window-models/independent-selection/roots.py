"""Small checks for re-rooting, proper cubes, and the all-row assertion."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random
from check import sums


def root_checks():
    identities = cubes = 0
    for mask in range(1, 1 << 10):
        points = {j for j in range(10) if mask >> j & 1}
        def event(x):
            return int(x-2 in points) + 2*int(x+3 in points)
        for shift in (-4, -1, 1, 4):
            left = Counter((event(x), event(x+shift)) for x in points if x+shift in points)
            right = Counter((event(z-shift), event(z)) for z in points if z-shift in points)
            assert left == right
            identities += 1
        hi = sums(points)
        for a, b, c in combinations(range(1, 7), 3):
            q = {0, a, b, c, a+b, b+c, c+a, a+b+c}
            if len(q) != 8:
                continue
            for x in points:
                if all(x+u in points for u in q):
                    assert hi[2*x+a+b+c] >= 4
                    cubes += 1
    q4 = {sum(3**j for j in range(4) if i >> j & 1) for i in range(16)}
    assert len(q4) == 16 and sums(q4)[40] == 8
    print("transport", identities, "proper cubes", cubes, "four-dimensional midpoint", sums(q4)[40])


def cap_set(n, seed):
    rng = Random(seed)
    order = list(range(4*n))
    rng.shuffle(order)
    points, counts = set(), Counter()
    for x in order:
        new = [x+y for y in points]
        if any(counts[v] == 4 for v in new):
            continue
        points.add(x)
        counts.update(new)
    assert sums(points) == counts
    return points, counts


def check_many():
    for n in (16, 32, 64, 128):
        count_s = total = safe = lost = 0
        safe_three = safe_four = lone_three = 0
        smallest = 1
        for seed in range(20):
            points, counts = cap_set(n, seed)
            for s in range(n, 2*n):
                if counts[s] != 4:
                    continue
                cut = s//2+1
                high = {y for y in points if cut <= y < 4*cut}
                eligible = sorted(y for y in high if y <= s)
                old = sums(high)
                rows2 = {f for f in range(2*cut, 4*cut) if old[f] == 2}
                rows1 = {f for f in range(2*cut, 4*cut) if old[f] == 1}
                def mask(y, rows):
                    return sum(1 << (f-2*cut) for f in rows if f-s+y in high)
                m2 = {y: mask(y, rows2) for y in eligible}
                m1 = {y: mask(y, rows1) for y in eligible}
                r3 = {v for v in range(2*cut, 4*cut) if old[v] == 3}
                r4 = {v for v in range(2*cut, 4*cut) if old[v] == 4}
                m3 = {y: mask(y, r3) for y in eligible}
                m4 = {y: mask(y, r4) for y in eligible}
                ok_three = 0
                ok = 0
                for ys in combinations(eligible, 4):
                    a, b, c, d = [m2[y] for y in ys]
                    u, v, w, z = [m1[y] for y in ys]
                    failure = bool((a & b & (c | d)) | (c & d & (a | b)) | (u & v & w & z))
                    e, f, g, h = [m3[y] for y in ys]
                    pair_bad = bool((e & f) | ((e | f) & (g | h)) | (g & h))
                    full_bad = pair_bad or failure or any(m4[y] for y in ys)
                    ok_three += not (pair_bad or failure)
                    safe_four += not full_bad
                    if seed == 0:
                        merged = high | {s-y for y in ys}
                        actual = sums(merged)
                        assert actual[s] == 4
                        assert failure == any(actual[f] > 4 for f in rows2 | rows1)
                        assert pair_bad == any(actual[f] > 4 for f in r3)
                        assert full_bad == any(actual[f] > 4 for f in range(2*cut, 4*cut))
                    ok += not failure
                candidates = comb(len(eligible), 4)
                assert ok >= ok_three >= 1
                safe_three += ok_three
                lone_three += ok_three == 1 and candidates > 1
                smallest = min(smallest, ok/candidates)
                count_s += 1
                total += candidates
                safe += ok
                lost += ok < candidates
        print("all rows", n, count_s, total, safe, lost, round(smallest, 6), safe_three, safe_four, lone_three)


if __name__ == "__main__":
    root_checks()
    check_many()
