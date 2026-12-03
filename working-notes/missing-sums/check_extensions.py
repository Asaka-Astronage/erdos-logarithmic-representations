"""Finite checks for the square-cell model, the window filter and arbitrary KW cutoffs."""
import json
import math
import os
import random

from finite_search import forbidden_by_window, profile
from verify_models import forced_word, has_sum


def square_cells(x, s, seed):
    rng = random.Random(seed)
    points = []
    for j in range(math.isqrt(x) + 1):
        cell = range(j * j, (j + 1) ** 2)
        points.extend(a for a in rng.sample(cell, min(s, len(cell))) if a <= x)
    # Python integers perform exact Boolean convolution by shifts.
    mask = sum(1 << a for a in points)
    targets = (1 << (x + 1)) - 2
    sums = 0
    for a in points:
        sums |= mask << a
    holes = (targets & ~sums).bit_count()
    return dict(test="square cells", x=x, s=s, seed=seed, holes=holes,
                fraction=holes / x, predicted=math.exp(-math.pi * s * s / 8))


def window_check():
    rng = random.Random(98201)
    checked = 0
    for limit in (1, 2, 3):
        for _ in range(20):
            x = rng.randrange(15, 100)
            points = set()
            for a in rng.sample(range(x + 1), rng.randrange(x + 2)):
                if profile(points | {a}, x)["local"] <= limit:
                    points.add(a)
            blocked = forbidden_by_window(points, x, limit)
            for a in set(range(x + 1)) - points:
                assert bool((blocked >> a) & 1) == (profile(points | {a}, x)["local"] > limit)
                checked += 1
    return dict(test="all insertions against exhaustive window profile", checked=checked)


def kw_intermediate():
    threshold = lambda i: 16 * 4 ** i
    rng = random.Random(813121)
    cases = 0
    for s in range(1, 5):
        for m in (threshold(s), threshold(s) + 3, 2 * threshold(s), threshold(s + 1) - 1):
            step = 2 ** s
            m0 = m - m % step
            available = sum(all(j < threshold(i) or (j + 1) % (2 ** i) == 0
                                for i in range(1, s + 1)) for j in range(m0))
            expected = 64 + sum(48 * (2 ** i) for i in range(1, s)) + (m - threshold(s)) // step
            assert available == expected
            for _ in range(3):
                assert not has_sum(forced_word(m0, s, threshold, rng), threshold)
                cases += 1
    return dict(test="KW intermediate lengths, forced words", checked=cases)


if __name__ == "__main__":
    if os.getloadavg()[0] > 18:
        raise SystemExit("One-minute load exceeds 18. No verification started.")
    print(json.dumps(window_check()), flush=True)
    print(json.dumps(kw_intermediate()), flush=True)
    for x in (100000, 1000000):
        for s in (1, 2, 3, 4):
            print(json.dumps(square_cells(x, s, 813121)), flush=True)
