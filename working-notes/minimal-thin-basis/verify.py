#!/usr/bin/env python3
"""Finite checks for minimal subbases. Uses only the Python standard library."""

from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
from random import Random


def sum_pairs(points, lo, hi):
    values = sorted(points)
    pairs = [[] for _ in range(hi - lo + 1)]
    for a, b in combinations_with_replacement(values, 2):
        if lo <= a + b <= hi:
            pairs[a + b - lo].append((a, b))
    return pairs


def stage(p, hi, height=1024):
    """One plane, identity change of coordinates, vertical shift zero."""
    modulus = p * p
    excluded = {-1 % p, -3 % p, -pow(3, -1, p) % p}
    squares = {x * x % p for x in range(1, p)}
    omega = next(x for x in range(1, p) if x not in squares | excluded)
    theta = 2 * omega * pow(1 + omega, -1, p) % p
    labels = {
        (x + p * (coefficient * x * x % p) + correction) % modulus
        for x in range(p)
        for coefficient in (1, omega, theta)
        for correction in (0, -p)
    }
    assert {(a + b) % modulus for a in labels for b in labels} == set(range(modulus))
    return {
        base + label
        for base in range(modulus, min(hi, (height + 1) * modulus) + 1, modulus)
        for label in labels
        if base + label <= hi
    }


def greedy_cover(support, lo, hi, reverse):
    pairs = sum_pairs(support, lo, hi)
    counts = list(map(len, pairs))
    assert min(counts) >= 1
    incident = {a: [] for a in support}
    for i, representations in enumerate(pairs):
        for a, b in representations:
            incident[a].append((i, b))
            if b != a:
                incident[b].append((i, a))
    retained = set(support)
    for a in sorted(support, reverse=reverse):
        affected = [i for i, b in incident[a] if b in retained]
        if all(counts[i] > 1 for i in affected):
            retained.remove(a)
            for i in affected:
                counts[i] -= 1
    fresh = sum_pairs(retained, lo, hi)
    assert counts == list(map(len, fresh))
    private = Counter(x for reps in fresh if len(reps) == 1 for x in set(reps[0]))
    assert set(private) == retained
    return retained, private, counts.count(1)


def cutoffs():
    for hi in (400, 800, 1600, 3200):
        support = stage(11, hi) | stage(23, hi)
        # The first stage covers [363, hi]. A finite two-digit basis covers
        # [0, 362] in the completed model used for the [0, hi] cutoffs.
        base = isqrt(362) + 1
        padding = set(range(base)) | set(range(0, 363, base))
        for lo, points in ((363, support), (0, support | padding)):
            print(f"interval=[{lo},{hi}] support={len(points)}", end="")
            for reverse in (False, True):
                cover, private, unique = greedy_cover(points, lo, hi, reverse)
                print(
                    f" {('desc' if reverse else 'asc')}="
                    f"{len(cover)}/{unique}/{max(private.values())}",
                    end="",
                )
            print()


def separate_stages():
    for p in (11, 23):
        modulus = p * p
        lo, hi = 3 * modulus, 4 * modulus - 1
        points = stage(p, hi)
        cover, _, unique = greedy_cover(points, lo, hi, False)
        print(f"stage p={p} [{lo},{hi}] {len(points)} -> {len(cover)}, unique={unique}")


def digit_family(k):
    labels = list(range(2 * k))
    forbidden = {(2 * i, 2 * i + 1) for i in range(k)}
    allowed = [pair for pair in combinations_with_replacement(labels, 2) if pair not in forbidden]
    reserved = len(allowed)
    radius = 64
    while True:
        trials = (radius - 4 * reserved - 2) // 6
        if trials >= 0 and 2 * radius * 3**trials < 4**trials:
            break
        radius *= 2
    rng = Random(1204)
    required = set(range(-radius, radius + 1)) - {0}
    while True:
        common = {rng.choice((-x, x)) for x in range(reserved + 1, radius + 1)}
        common_sums = {x + y for x in common for y in common}
        if required <= common_sums:
            assert 0 not in common_sums
            break
    digits = {i: set(common) for i in labels}
    for magnitude, (i, j) in enumerate(allowed, 1):
        digits[i].add(magnitude)
        digits[j].add(-magnitude)
    digits[-1] = set.union(*digits.values())
    for i, j in combinations_with_replacement(digits, 2):
        assert bool(digits[i] & {-d for d in digits[j]}) == ((i, j) not in forbidden)
        assert common <= digits[i] <= set(range(-radius, radius + 1))
    return radius, digits


def sum_bits(points):
    point_bits = sum(1 << x for x in points)
    sums = 0
    for x in points:
        sums |= point_bits << x
    return sums


def holes(sums, lo, hi):
    mask = (1 << (hi - lo + 1)) - 1
    missing = mask ^ ((sums >> lo) & mask)
    result = []
    while missing:
        bit = missing & -missing
        result.append(lo + bit.bit_length() - 1)
        missing ^= bit
    return result


def all_reps(points, target):
    return sorted((x, target - x) for x in points if 2 * x <= target and target - x in points)


def witness_windows():
    lo, hi = 363, 650
    small, _, _ = greedy_cover(stage(11, hi) | stage(23, hi), lo, hi, False)
    x0 = min(small)
    target = next(
        n for n in range(lo, hi + 1)
        if len(all_reps(small, n)) == 2
        and all(x0 < x < y for x, y in all_reps(small, n))
        and n - x0 not in small
    )
    radius, digits = digit_family(2)
    modulus = 2 * radius + 1
    translation = 1600
    seed = small | {x + translation for x in small}
    targets = (target, target + 2 * translation)
    labels = {}
    for n in targets:
        pairs = all_reps(seed, n)
        assert len(pairs) == 2 and all(x < y for x, y in pairs)
        assert all(x not in labels and y not in labels for x, y in pairs)
        for i, (x, y) in enumerate(pairs):
            labels[x], labels[y] = 2 * i, 2 * i + 1
    background = {
        modulus * x + d for x in seed for d in digits[labels.get(x, -1)]
    }
    before = sum_bits(background)
    anchor = modulus * x0 + min(digits[-1])
    witness1, witness2 = (modulus * n for n in targets)
    planted1 = witness1 - anchor
    planted2 = witness2 - planted1
    assert anchor in background and planted1 not in background and planted2 not in background
    after_first = background | {planted1}
    after_second = after_first | {planted2}
    assert all_reps(after_first, witness1) == [(anchor, planted1)]
    assert all_reps(after_second, witness1) == [(anchor, planted1)]
    assert all_reps(after_second, witness2) == [(planted1, planted2)]
    assert not all_reps(after_second - {anchor}, witness1)
    assert not all_reps(after_second - {planted1}, witness2)
    after = sum_bits(after_second)
    for shift, witness in ((0, witness1), (2 * translation, witness2)):
        lower, upper = modulus * (lo + shift) - radius, modulus * (hi + shift) + radius
        assert holes(before, lower, upper) == [witness]
        assert holes(after, lower, upper) == []
        print(f"witness window [{lower},{upper}] {upper - lower + 1} targets, missing {witness} -> 0")
    print(f"modulus={modulus}, original q={targets}, anchor={anchor}, partners={planted1},{planted2}")


if __name__ == "__main__":
    cutoffs()
    separate_stages()
    witness_windows()
