"""Exact finite checks for PROOF.md. Run with python3 check_line1.py."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb


def representations(points):
    return Counter(a + b for a, b in combinations_with_replacement(points, 2))


def differences(points):
    return Counter(b - a for a, b in combinations(points, 2))


def triangles(points):
    return Counter((b - a, c - b) for a, b, c in combinations(points, 3))


def cube_correlations(u, v):
    sums = Counter(x + y for x in u for y in v)
    lhs = sum(comb(n, 3) for n in sums.values())
    a, b = triangles(u), triangles(v)
    rhs = sum(m * b[q, p] for (p, q), m in a.items())
    return lhs, rhs


def check_small(n=13):
    good = cases = splits = positive_splits = diagonal_only = 0
    for mask in range(1 << n):
        points = [j for j in range(n) if mask >> j & 1]
        sums = representations(points)
        for cut in range(1, n):
            u = [a for a in points if a < cut]
            v = [a for a in points if a >= cut]
            lhs, rhs = cube_correlations(u, v)
            assert lhs == rhs
            splits += 1
            positive_splits += (lhs > 0)
        pts = set(points)
        has_pattern = False
        has_strict_pattern = False
        for x, middle, last in combinations(points, 3):
            p, q = middle - x, last - middle
            for y in points:
                if last <= y and y + q in pts and y + q + p in pts:
                    has_pattern = True
                    has_strict_pattern |= last < y
        assert has_pattern == (max(sums.values(), default=0) > 2)
        diagonal_only += (has_pattern and not has_strict_pattern)
        if has_pattern:
            continue
        good += 1
        d = differences(points)
        doubles = [s for s, r in sums.items() if r == 2]
        has_diagonal = {2 * x for x in points}
        assert sum(comb(v, 2) for v in d.values()) == sum(
            1 if s in has_diagonal else 2 for s in doubles
        )
        assert sum(v * v for v in d.values()) <= 3 * comb(len(points), 2)
        for h in d:
            starts = [x for x in points if x + h in points]
            for k, multiplicity in differences(starts).items():
                assert multiplicity <= 1 + int(h == k)
        patterns = {}
        for a, b, c in combinations(points, 3):
            patterns.setdefault((b - a, c - b), []).append(a)
        for (p, q), xs in patterns.items():
            ys = patterns.get((q, p), [])
            assert all(y - x in {-q, 0, p} for x in xs for y in ys)
            if ys and p != q:
                assert min(len(xs), len(ys)) == 1 and max(len(xs), len(ys)) <= 3
            cases += len(xs) * len(ys)
    print(f"[0,{n}): subsets={1 << n}, B2[2]={good}, "
          f"cuts={splits}, nonzero triple counts={positive_splits}, "
          f"reflected placements in B2[2]={cases}, diagonal-only violations={diagonal_only}")


def sidon_digit(prime):
    return [2 * prime * i + i * i % prime for i in range(prime)]


def grid(k, prime, spacing, *, staged=False):
    # The rows used below have k prime. There is no primality search.
    bottom, top = sidon_digit(prime), sidon_digit(k)
    h = 2 * prime * prime
    b = max(2, spacing + 1)
    v = 1 + b * max(top)
    offset = 2 * v * h + 1 if staged else 1
    blocks = [[offset + x + b * h * t for x in bottom] for t in top]
    return h, blocks


def check_grid(k, q, ell):
    h, blocks = grid(k, q, ell)
    points = [x for column in blocks for x in column]
    short_types = set.intersection(*(set(differences(col)) for col in blocks))
    sums = representations(points)
    assert len(short_types) == comb(q, 2) and 8 * len(short_types) >= h
    assert max(sums.values()) == 2
    doubles = sum(value == 2 for value in sums.values())
    assert doubles == comb(q, 2) * comb(k, 2)
    assert all(cube_correlations(left, right) == (0, 0)
               for left, right in combinations(blocks, 2))
    print(f"K={k}, L={ell}, H={h}: points={len(points)}, "
          f"common differences={len(short_types)}, r=2 sums={doubles}, "
          f"max r={max(sums.values())}, reversed triple matches=0")


def check_two_stages():
    # Extend an arbitrary B2[2] seed. q > max(old) enforces separation.
    initial = [1, 2, 3, 4]
    h, blocks = grid(3, 11, 2, staged=True)
    added = [x for col in blocks for x in col]
    assert 11 > max(initial)
    old, mixed, new = representations(initial), Counter(
        a + b for a in initial for b in added), representations(added)
    assert max(old) < min(mixed) and max(mixed) < min(new)
    assert max(mixed.values()) == 1
    assert max(representations(initial + added).values()) == 2
    print(f"extension: H={h}, old={len(initial)}, new={len(added)}, "
          f"mixed maximum=1, total maximum=2")


if __name__ == "__main__":
    check_small()
    for k, q, ell in [(3, 11, 1), (5, 23, 4), (7, 47, 8)]:
        check_grid(k, q, ell)
    check_two_stages()
