"""Ordinary integer checks for one Bhalla packet, laminated digits, and long gaps."""
from collections import Counter
from itertools import combinations
from math import isqrt, prod


def bhalla(p):
    squares = {a*a % p for a in range(p)}
    m = next(t for t in range(2, p) if t not in squares
             and (t + 1) % p and (3*t + 1) % p and (t + 3) % p)
    curves = (m + 1, m*(m + 1), 2*m)
    return {u + offset + 2*p*(a*u*u % p) for a in curves
            for u in range(p) for offset in (0, p)}


def bit_support(points):
    mask = 0
    for x in points:
        mask |= 1 << x
    return mask


def sum_support(points):
    mask = bit_support(points)
    result = 0
    for a in points:
        result |= mask << a
    return result


def missing_runs(covered, size):
    lengths = Counter()
    run = 0
    for bit in covered.to_bytes((size + 7)//8, 'little'):
        for i in range(min(8, size)):
            if bit & (1 << i):
                if run:
                    lengths[run] += 1
                run = 0
            else:
                run += 1
        size -= min(8, size)
    if run:
        lengths[run] += 1
    return lengths


def single_stage(p, k=3):
    base = bhalla(p)
    m = 2*p*p
    lo_mask = (1 << m) - 1
    digit_counts = Counter(x+y for x in base for y in base)
    cyclic = Counter()
    for total, count in digit_counts.items():
        cyclic[total % m] += count
    assert len(cyclic) == m and max(cyclic.values()) <= 144
    assert max(digit_counts.values()) <= 72
    if p <= 61:
        old = {0, 1, 3}
        points = {p+a+j*m for a in base for j in (0,1)} | old
        counts = all_pairs(points)
        start = m+2*p
        assert all(counts[n] for n in range(start, 2*start))
        assert max(counts.values()) <= 240
    sums = sum_support(base)
    low_support, high_support = sums & lo_mask, sums >> m
    runs_low = missing_runs(low_support, m)
    runs_high = missing_runs(high_support, m)
    # Independently expand all points and add their bitsets for the smaller primes.
    middle = ((1 << ((2*k-2)*m)) - 1) << m
    boundary = low_support | middle | (high_support << ((2*k-1)*m))
    if p <= 101:
        lifted = {a + j*m for a in base for j in range(k)}
        assert sum_support(lifted) == boundary
    assert missing_runs(boundary, 2*k*m) == runs_low + runs_high
    tails = [sum(max(l-w, 0)*n for l, n in (runs_low+runs_high).items())
             for w in (0, 1, 3, 7, 15)]
    assert 0 in base and min(base - {0}) == p
    print("p", p, "X", 2*k*m-1, "base", len(base), "cyclic peak", max(cyclic.values()),
          "low/high holes", m-low_support.bit_count(), m-high_support.bit_count(),
          "longest", max(runs_low+runs_high), "endpoint counts", tails)


def small_digit(m):
    width = isqrt(m) + 1
    digits = set(range(width)) | set(range(0, m, width))
    return {(a + m//2) % m for a in digits}


def all_pairs(points):
    return Counter(x+y for x in points for y in points)


def word_check():
    mods = (3, 37, 1151)
    blocks = [small_digit(m) for m in mods]
    seed = {1, 2, 3, 4}
    for m, base in zip(mods, blocks):
        assert len({(x+y) % m for x in base for y in base}) == m
    for depth in (1, 2):
        layers = {}
        for idx in combinations(range(len(mods)), depth):
            points = seed
            for i in idx:
                points = {a+mods[i]*t for a in blocks[i] for t in points}
            modulus = prod(mods[i] for i in idx)
            sums = sum_support(points)
            assert (sums >> (3*modulus)) & ((1 << (6*modulus))-1) == (1 << (6*modulus))-1
            assert min(points) >= modulus and max(points) < 5*modulus
            layers.setdefault(idx[-1], set()).update(points)
        old = set()
        combined = Counter()
        for j, points in layers.items():
            modulus, base = mods[j], blocks[j]
            # Only heights can vary inside the top packet.
            heights = {a//modulus for a in points}
            assert points == {b+modulus*t for b in base for t in heights}
            digit_sums = all_pairs(base)
            height_sums = all_pairs(heights)
            predicted = Counter()
            for s, n in digit_sums.items():
                for h, v in height_sums.items():
                    predicted[s+modulus*h] += n*v
            cyclic = Counter()
            for s, n in digit_sums.items():
                cyclic[s % modulus] += n
            assert max(predicted.values()) <= max(cyclic.values()) * max(height_sums.values())
            mixed = Counter(a+b for a in old for b in points)
            assert old.isdisjoint(points)
            assert not (combined.keys() & (predicted.keys() | mixed.keys()))
            combined.update(predicted)
            for s, n in mixed.items():
                combined[s] += 2*n
            old.update(points)
        assert all_pairs(old) == combined
        print("toy depth", depth, "words", len(list(combinations(mods, depth))),
              "points", len(old), "global peak", max(combined.values()),
              "common interval and ordered convolution: OK")


if __name__ == "__main__":
    for p in (13, 31, 61, 101, 251):
        single_stage(p)
    word_check()
