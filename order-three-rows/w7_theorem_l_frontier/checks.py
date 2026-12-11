"""Small exact counts for the digit and carry lemmas in REPORT.md."""
from collections import Counter
from itertools import combinations, product
from math import comb, floor, log, sqrt


def convolve(first, second):
    counts = Counter()
    for a, weight_a in first.items():
        for b, weight_b in second.items():
            counts[a + b] += weight_a * weight_b
    return counts


def triples(points):
    singles = Counter(set(points))
    return convolve(convolve(singles, singles), singles)


def occupancy_probability(boxes, balls, cap):
    # Assign i of the j labelled balls to the last box.
    counts = [1] + [0] * balls
    choose = [[comb(j, i) for i in range(min(j, cap) + 1)] for j in range(balls + 1)]
    for _ in range(boxes):
        counts = [sum(c * counts[j-i] for i, c in enumerate(row))
                  for j, row in enumerate(choose)]
    return counts[balls] / boxes**balls


def occupancy_checks():
    assert occupancy_probability(3, 3, 1) == 6 / 27
    print("p, dilute_balls, P(full_peak<=2), P(full_peak<=4), P(dilute_peak<=2)")
    for p in (11, 31, 61, 127, 257):
        dilute = floor(p/sqrt(log(p)))
        print(p, dilute, *(f"{x:.7g}" for x in
              (occupancy_probability(p, p, 2), occupancy_probability(p, p, 4),
               occupancy_probability(p, dilute, 2))))


def mask_checks():
    print("bits, masks, smallest_peak, largest_peak, largest_support")
    for k in range(1, 5):
        peaks, supports = [], []
        for positions in combinations(range(3 * k), k):
            points = {0}
            for i in positions:
                points |= {a + (1 << i) for a in points}
            counts = triples(points)
            peaks.append(max(counts.values()))
            supports.append(len(counts))
            assert sum(counts.values()) == 8**k and len(counts) <= 4**k
        print(3 * k, len(peaks), min(peaks), max(peaks), max(supports))


def parabola_checks():
    print("p, size_B, mixed_cyclic_holes, pure_B_integer_peak, pure_S_integer_peak")
    for p in (11, 17, 31, 61):
        squares = {x*x % p for x in range(p)}
        w = next(x for x in range(1, p) if x not in squares
                 and x not in {p-1, p-3, -pow(3, -1, p) % p})
        theta = 2 * w * pow(1+w, -1, p) % p
        low = {(x + p*((a*x*x) % p) - borrow) % (p*p)
               for a in (1, w, theta) for x in range(p) for borrow in (0, p)}
        high = {p*p*t for t in range(p)}
        pair_residues = {(x+y) % (p*p) for x in low for y in low}
        holes = (p*p-len(pair_residues))*p
        assert holes == 0
        print(p, len(low), holes, max(triples(low).values()), max(triples(high).values()))


def digits(n, p):
    return n % p, (n // p) % p, n // (p*p)


def vector_sum(a, b, p):
    return tuple((x+y) % p for x, y in zip(a, b))


def reverse_check(points, p):
    raw = {digits(n, p) for n in points}
    shifts = {(0, i % p, j % p) for i, j in product(range(3), repeat=2)}
    gamma = {vector_sum(v, s, p) for v in raw for s in shifts}
    totals = Counter()
    for a, b, c in product(gamma, repeat=3):
        totals[vector_sum(vector_sum(a, b, p), c, p)] += 1
    ordinary = triples(points)
    assert all(digits(n, p) in totals for n in ordinary if n < p**3)
    assert max(totals.values(), default=0) <= 27*len(shifts)**3*max(ordinary.values(), default=0)


if __name__ == "__main__":
    occupancy_checks()
    mask_checks()
    parabola_checks()
    for mask in range(256):
        reverse_check([n for n in range(8) if mask & (1 << n)], 2)
    for points in ([1, 2, 8, 13], [3, 6, 7, 19, 25], [0, 4, 18, 27, 46, 91]):
        reverse_check(points, 5)
    print("Reverse carry checks passed for 256 binary and 3 base-five inputs.")
