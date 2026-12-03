"""Integer certificates for the two complementary parabola pairs."""
from collections import Counter
from math import isqrt
import heapq

REPLICAS = (0, 1, 3, 7)


def records():
    for family in range(2):
        for left in range(8):
            for right in range(8):
                start = left + right
                for carry in range(start // 8, (start + 1) // 8 + 1):
                    for wrap in (0, 1):
                        copies = 2 if 2 <= start % 8 <= 4 else 1
                        for _ in range(copies):
                            yield family, left, right, carry, wrap


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def make_stage(p):
    assert prime(p) and p > 7 and p % 8 in (3, 5)
    rows = list(records())
    assert len(rows) == 384 and prime(389)
    sidon = [2 * 389 * i + i * i % 389 for i in range(1, len(rows) + 1)]
    offset = 2 * (max(sidon) + 1)
    tags = [32 * (v + offset) for v in sidon]
    center = 5 * (max(tags) + 8)
    unit = 10 * (p * p + p)
    curves = ((2, 2), (3, 3 * pow(2, -1, p) % p))
    digits = {(a, b): [x + p * (a * x * x % p) for x in range(p)
                         if 8 * x // p == b]
              for slopes in curves for a in slopes for b in range(8)}
    points = []
    for tag, (family, i, j, carry, wrap) in zip(tags, rows):
        a, b = curves[family]
        points.extend((center - tag) * unit + x for x in digits[a, i])
        for shift in REPLICAS:
            base = (center + tag + shift) * unit - carry * p - wrap * p * p
            points.extend(base + x for x in digits[b, j])
    assert len(points) == len(set(points))
    points.sort()
    assert min(y-x for x, y in zip(points, points[1:])) > 7*p/8
    return points, 2 * center * unit, unit


def all_sums(points):
    # Merge the increasing rows indexed by the smaller summand.
    heap = [(2 * a, i, i) for i, a in enumerate(points)]
    heapq.heapify(heap)
    last = None
    count = 0
    hist = Counter()
    while heap:
        n, i, j = heap[0]
        if n != last:
            if last is not None:
                hist[count] += 1
            last, count = n, 0
        count += 1 if i == j else 2
        if j + 1 < len(points):
            heapq.heapreplace(heap, (points[i] + points[j+1], i, j+1))
        else:
            heapq.heappop(heap)
    hist[count] += 1
    assert sum(k * v for k, v in hist.items()) == len(points) ** 2
    return dict(sorted(hist.items()))


def test_window(p, points, start, unit):
    occupied = set(points)
    hist = Counter()
    checked = 0
    full_shifts = None
    for u in range(p):
        for v in range(p):
            t = start + u + p * v
            roots = [w for w in points if 2*w > t and t - w in occupied]
            assert t % 2 or t // 2 not in occupied
            hist[len(roots)] += 1
            assert 2 <= len(roots) <= 4
            if 3*p <= 8*u < 5*p:
                assert len(roots) == 4
            if len(roots) == 4:
                cut = t // 2 + 1
                assert all(cut <= w + j*unit < 4*cut and w + j*unit in occupied
                           for w in roots for j in REPLICAS)
                checked += 1
                if full_shifts is None:
                    moves = Counter(y-w for w in roots for y in points if y > w)
                    full_shifts = (t, len([d for d in moves if moves[d] >= 2]),
                                   len([d for d in moves if moves[d] == 4]))
    return dict(sorted(hist.items())), checked, full_shifts


def digit_counts(p):
    # No band coordinates used here. Count every possible lifted labelled pair.
    curves = ((2, 2), (3, 3 * pow(2, -1, p) % p))
    sizes = Counter()
    unrestricted = Counter()
    field = [0] * (p * p)
    for a, b in curves:
        for x in range(p):
            for y in range(p):
                u = (x+y) % p
                z = (a*x*x % p) + (b*y*y % p)
                field[u + p*(z%p)] += 1
                box = 8*x//p + 8*y//p
                for k in range(box//8, (box+1)//8+1):
                    for e in (0, 1):
                        n = x+y + p*(z-k) - e*p*p
                        sizes[n] += 1 + (2 <= box % 8 <= 4)
                # Control without partition-dependent lower carries or duplicates.
                for k in (0, 1):
                    for e in (0, 1):
                        n = x + y + p*(z-k) - e*p*p
                        unrestricted[n] += 1
    assert set(field) == {2} and max(sizes.values()) <= 4
    assert min(sizes[n] for n in range(p*p)) >= 2
    assert all(sizes[n] == 4 for n in range(p*p) if 3*p <= 8*(n%p) < 5*p)
    window = Counter(sizes[n] for n in range(p*p))
    control_max = max(unrestricted[n] for n in range(p*p))
    control_n = next(n for n in range(p*p) if unrestricted[n] == control_max)
    return dict(sorted(window.items())), (control_max, control_n)


if __name__ == "__main__":
    print("records", len(list(records())))
    for p in (11, 13, 19, 29, 53, 101, 211):
        digit_hist, control = digit_counts(p)
        print("digits", p, digit_hist, "unrestricted carries without duplicates (max U,t-offset)", control, flush=True)
        if p > 29:
            continue
        points, start, unit = make_stage(p)
        hist, checked, witness = test_window(p, points, start, unit)
        assert hist == digit_hist
        print("integer", p, "points", len(points), "start", start, "width", p*p,
              "min_gap", min(y-x for x,y in zip(points,points[1:])),
              "four_checked", checked, "A", 0, "first t, all two-or-more, all four", witness,
              flush=True)
        if p in (11, 13):
            global_hist = all_sums(points)
            assert max(global_hist) == 8
            print("global", p, global_hist, flush=True)
