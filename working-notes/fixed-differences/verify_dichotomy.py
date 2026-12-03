"""Integer checks for the finite identities and witnesses in the dichotomy report."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod


def reps(left, right=None, modulus=None):
    if right is None:
        right = left
    if modulus is None:
        return Counter(x + y for x in left for y in right)
    return Counter((x + y) % modulus for x in left for y in right)


def subsets(points):
    for size in range(len(points) + 1):
        yield from combinations(points, size)


def check_transfer():
    for points in subsets(range(8)):
        original = set(points)
        shifted = {x + 1 for x in original}
        joined = original | shifted
        overlap = original & shifted
        starts = {x for x in joined if x + 1 in joined}
        bridges = {x + 1 for x in original if x + 1 not in original and x + 2 in original}
        assert starts == original | bridges
        r, u, j = reps(original), reps(joined), reps(overlap)
        correction = reps(original, overlap) + reps(shifted, overlap)
        for n in range(17):
            assert u[n] == r[n] + 2 * r[n - 1] + r[n - 2] - 2 * correction[n] + j[n]
        for length in range(2, 6):
            for base in range(length, 2 * length):
                digits = range(length)
                digit_reps = reps(digits)
                lifted = {base * x + d for x in original for d in digits}
                actual = reps(lifted)
                for n in range(2 * base * 8 + 1):
                    k, s = divmod(n, base)
                    assert actual[n] == digit_reps[s] * r[k] + digit_reps[s + base] * r[k - 1]
                assert max(actual.values(), default=0) == length * max(r.values(), default=0)
                adjacent = sum(x + 1 in lifted for x in lifted)
                assert adjacent == (length - 1) * len(original) + (base == length) * len(overlap)
    digits = {0, 2, 5, 12, 20}
    counts = reps(digits, modulus=24)
    assert max(counts.values()) == 2 and [counts[i] for i in range(3)] == [2, 2, 2]
    assert all((x + 1) % 24 not in digits for x in digits)
    for length in (2, 3, 16, 64):
        packet = {24 * k + d for k in range(length) for d in digits}
        peak = max(reps(packet).values())
        union = packet | {x + 1 for x in packet}
        amplified = reps(union)[24 * (length - 1) + 2]
        assert peak <= 2 * length and amplified >= 8 * (length - 1)
    print("transfer: 256 input sets, all 14 digit masks, sharpness mask mod 24: PASS")


def check_run_caps():
    expected_lengths = (2, 5, 7, 12, 14, 18, 22)
    expected_counts = (1, 5, 11, 37, 71, 237, 461)
    for cap, length, count in zip(range(1, 8), expected_lengths, expected_counts):
        stack = [(0,)]
        valid = []
        while stack:
            points = stack.pop()
            if max(reps(points).values()) > cap:
                continue
            valid.append(points)
            for step in (1, 2):
                stack.append((*points, points[-1] + step))
        assert len(valid) == count
        assert max(p[-1] + 2 for p in valid) == length
    print("positive-mass run bounds:", *expected_lengths, "PASS")


def ceil_sqrt(number):
    root = isqrt(number)
    return root + (root * root != number)


def check_cyclic():
    # Lucas--Lehmer for a prime exponent, using no prime table.
    exponent = 521
    assert all(exponent % d for d in range(2, isqrt(exponent) + 1))
    prime = 2**exponent - 1
    value = 4
    for _ in range(exponent - 2):
        value = (value * value - 2) % prime
    assert value == 0
    cap, width = 192, 37
    size = ceil_sqrt(cap * prime)
    holes = 4 * cap * width * size
    numerators = [
        holes + cap * ceil_sqrt((2 * width + 1) * j * size * prime)
        for j in (1, 2, 3)
    ]
    assert holes * prod(numerators) < prime**3

    # Independently exhibit a small far-spaced basis. The theorem is analytic.
    prime = 257
    sample = {
        2, 5, 9, 14, 17, 20, 23, 27, 30, 33, 37, 40, 43, 46, 49, 53, 56, 60, 63,
        66, 69, 72, 75, 79, 84, 88, 93, 98, 101, 104, 107, 110, 115, 118, 122,
        125, 129, 133, 137, 140, 144, 147, 152, 155, 158, 161, 164, 169, 174,
        178, 181, 186, 189, 192, 195, 198, 203, 208, 212, 215, 219, 224, 228,
        231, 236, 241, 244, 247, 252, 255,
    }
    counts = reps(sample, modulus=prime)
    assert len(counts) == prime and max(counts.values()) == 36
    assert all((a + h) % prime not in sample for a in sample for h in (1, 2))
    diffs = Counter((x - y) % prime for x in sample for y in sample)
    assert sum(v * v for v in diffs.values()) == sum(v * v for v in counts.values())
    W = {0, 1, 4, 11}
    for target in (0, 1, 128, 256):
        removed = sum(
            1 for t in range(prime) for x in sample
            if (x + t) % prime in W and (target - 2*t - x) % prime in sample
        )
        assert removed == sum(diffs[(2 * w - target) % prime] for w in W)
    high = {0, 2, 5}
    lifted = {prime * e + d for e in high for d in sample}
    result, low, hi = reps(lifted), reps(sample), reps(high)
    for n in range(12 * prime):
        k, s = divmod(n, prime)
        assert result[n] == low[s] * hi[k] + low[s + prime] * hi[k - 1]
    print(f"separation: rational bound p=2^521-1, H=37; mod 257 witness size {len(sample)}, "
          f"maximum {max(counts.values())}: PASS")


def v_two(n):
    return (n & -n).bit_length() - 1


def ruler(depth):
    base = 2 ** (depth + 1)
    points = [0]
    for i in range(1, 2**depth):
        points.append(points[-1] + depth * base ** v_two(i))
    return points


def check_gaps():
    points = ruler(4)
    for chain in subsets(points):
        alphabet = {b - a for a, b in zip(chain, chain[1:])}
        assert len(chain) <= 2 ** len(alphabet)
    points = ruler(9)
    all_points = set(points)
    for q in range(1, 11):
        bad = sum(v_two(i) >= q for i in range(1, len(points)))
        assert Fraction(bad, len(points) - 1) <= Fraction(1, 2**q)
    # Recover a proper cube from the whole word without assuming its directions.
    directions = []
    vertices = points
    while len(vertices) > 1:
        edges = list(zip(vertices, vertices[1:]))
        step = Counter(b - a for a, b in edges).most_common(1)[0][0]
        starts = []
        used = set()
        for a, b in edges:
            if b - a == step and a not in used and b not in used:
                starts.append(a)
                used.update((a, b))
        assert starts
        directions.append(step)
        vertices = starts
    cube = set(vertices)
    for step in reversed(directions):
        copy = {x + step for x in cube}
        assert cube.isdisjoint(copy)
        cube |= copy
    assert cube <= all_points and len(cube) == 2 ** len(directions)
    central = min(cube) + max(cube)
    assert reps(cube)[central] == len(cube)
    print(f"gap criterion: all 2^16 subsequences, plus a {len(cube)}-vertex cube: PASS")


def check_stage_code():
    for D in (1, 2, 3):
        ranks = range(D)
        rank_pairs = list(combinations_with_replacement(ranks, 2))
        count = len(rank_pairs)
        forbidden = D * (D - 1) // 2
        w = [8 * (32 * (count + 1))**k for k in range(2 * forbidden + 1)]
        pairs = [(a, b, z) for z, (a, b) in enumerate(rank_pairs, 1)]
        signed = {(rank, k): set() for rank, k in product(ranks, range(len(w)))}
        for k, step in enumerate(w):
            for a, b, tag in pairs:
                signed[a, k].add(tag * step)
                signed[b, k].add(-tag * step)
        masks = list(combinations(range(len(w)), forbidden))
        assert all(len(set(u) | set(v)) < len(w) for u, v in product(masks, repeat=2))
        for k in range(len(w)):
            for a, b in product(ranks, repeat=2):
                assert signed[a, k] & {-x for x in signed[b, k]}
                if a != b:
                    assert not signed[a, k] & signed[b, k]

        # Sample clusters include differences in exclusion bands and between them.
        cluster_gaps = sorted({1, w[0], w[0] // 4, w[-1], 4 * count * w[-1] + 1})
        for gaps in product(cluster_gaps, repeat=D - 1):
            raw = [0]
            for gap in gaps:
                raw.append(raw[-1] + gap)
            safe = [k for k, step in enumerate(w)
                    if all(not (step <= 4 * (y - x) <= 16 * count * step)
                           for x, y in combinations(raw, 2))]
            assert len(w) - len(safe) <= forbidden
            output = sorted({x + t for i, x in enumerate(raw) for k in safe for t in signed[i, k]})
            assert all(4 * (b - a) >= w[0] for a, b in zip(output, output[1:]))
            assert reps(raw).keys() <= reps(output).keys()
        # Two distinct clusters and an unfiltered prefix from the same stage.
        largest = count * w[-1]
        common_shift = 100 * largest
        group_a = [10 * common_shift + i * w[0] for i in ranks]
        group_b = [20 * common_shift + i * w[-1] for i in ranks]
        prefix = {0, 1, 3}
        original = prefix | set(group_a) | set(group_b)
        all_offsets = set().union(*signed.values())
        staged = {common_shift + x + offset for x in prefix for offset in all_offsets}
        for group in (group_a, group_b):
            for k, step in enumerate(w):
                if any(step <= 4 * (y - x) <= 16 * count * step
                       for x, y in combinations(group, 2)):
                    continue
                for rank, x in enumerate(group):
                    staged.update(common_shift + x + offset for offset in signed[rank, k])
        covered = reps(staged)
        assert all(n + 2 * common_shift in covered for n in reps(original))
    print("single-basis shift code: D=1,2,3, forbidden-level pairs and integer clusters: PASS")


def check_recurrent_prefixes():
    original = sorted(4**k + d for k in range(76) for d in (0, 1))
    D = 2
    cap = max(reps(original).values())
    copied = set()
    previous = 0
    for j in range(1, 23):
        center = 4 ** (3 * j + 4)
        assert center > 10 * (previous + original[j] + 1)
        assert center >= 4**j * (j + 1)**2
        tail = [e for e in original if 2 * e >= center]
        assert all(y - x > 2 * previous for x, y in zip(tail, tail[D:]))
        copied.update(center + e for e in original[:j + 1])
        previous = center
    mixed_reps = reps(original, copied)
    assert max(mixed_reps.values()) <= cap + D
    assert max(reps(copied).values()) <= 2 * (cap + D)
    assert max(reps(set(original) | copied).values()) <= 5 * cap + 4 * D
    print("recurrent prefixes: 22 stages, fixed-width window and mixed-sum bounds: PASS")


if __name__ == "__main__":
    check_transfer()
    check_run_caps()
    check_cyclic()
    check_gaps()
    check_stage_code()
    check_recurrent_prefixes()
