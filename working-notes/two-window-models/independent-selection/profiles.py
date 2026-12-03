"""Test moving endpoint intervals and the binary row family."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction
from math import factorial

from check import sums


def intervals():
    cases = sparse = 0
    for n in range(2, 7):
        grid = range(n // 2 + 1, 2*n)
        for mask in range(1 << len(grid)):
            cell = {y for j, y in enumerate(grid) if mask >> j & 1}
            bands = [{y for y in cell if s//2 < y <= s} for s in range(n, 2*n)]
            for a in range(1, n + 1):
                thin = [b for b in bands if len(b) < a]
                union = set().union(*thin)
                assert len(union) <= 2*(a-1)
                if thin:
                    assert union == thin[0] | thin[-1]
                cases += 1
                sparse += bool(union)
    print("intervals", cases, sparse)


def profiles():
    # All sets in [0,11], each admissible first target and all pairs of test rows.
    # Count separately ordinary target pairs to verify the profile calculation.
    cases = multiple = 0
    max_replacements = 0
    for mask in range(1 << 12):
        points = {i for i in range(12) if mask >> i & 1}
        counts = sums(points)
        if max(counts.values(), default=0) > 4:
            continue
        for s, num in counts.items():
            if num != 4:
                continue
            cut = s//2+1
            high = {y for y in points if cut <= y < 4*cut}
            eligible = sorted(y for y in high if y <= s)
            original = {y for y in eligible if s-y in points}
            assert len(original) == 4
            for f, g in combinations(range(2*cut, 4*cut), 2):
                def signature(y):
                    return (f-s+y in high, g-s+y in high)
                old = Counter(map(signature, original))
                cnt = Counter(map(signature, eligible))
                ways = 1
                for cell, m in old.items():
                    ways *= factorial(cnt[cell]) // (factorial(m) * factorial(cnt[cell]-m))
                direct = 0
                for choice in combinations(eligible, 4):
                    if Counter(map(signature, choice)) != old:
                        continue
                    low = {s-y for y in choice}
                    # The old high-high contribution stays fixed.
                    for n in (f, g):
                        assert sum(n-x in high for x in low) == sum(
                            n-(s-y) in high for y in original)
                    direct += 1
                assert ways == direct
                cases += 1
                multiple += ways > 1
                max_replacements = max(ways, max_replacements)
    print("profiles", cases, multiple, max_replacements)


def tree(depth):
    labels = 1 << depth
    vertices = range(4*labels)
    hit = [set() for _ in vertices]
    row_sizes = []
    def add(members):
        row = len(row_sizes)
        row_sizes.append(len(members))
        for v in members:
            hit[v].add(row)
    for pair in combinations(range(4), 2):
        add([v for v in vertices if v//labels in pair])
    for level in range(depth):
        for node in range(1 << level):
            for a, b in combinations(range(4), 2):
                for c in set(range(4)) - {a, b}:
                    for side in (0, 1):
                        members = []
                        for v in vertices:
                            colour, label = divmod(v, labels)
                            child = label >> (depth-1-level)
                            if (child == 2*node+side and colour in (a, b)) or (
                                    child == 2*node+1-side and colour == c):
                                members.append(v)
                        add(members)
    assert max(row_sizes) * 2 <= 4*labels
    norm_sq = sum(Fraction(n, 4*labels)**2 for n in row_sizes)
    assert norm_sq == Fraction(3, 2) + Fraction(27, 4)*(1-Fraction(1, labels))
    # For a 4-tuple to visit any row three times, one triple of its positions must.
    bits = [sum(1 << r for r in h) for h in hit]
    good = 0
    for four in product(vertices, repeat=4):
        a, b, c, d = (bits[v] for v in four)
        safe = not ((a & b & (c | d)) | (c & d & (a | b)))
        if safe:
            assert len({v//labels for v in four}) == 4
            assert len({v % labels for v in four}) == 1
            good += 1
    assert good == 24*labels
    print("tree", depth, len(row_sizes), norm_sq, good, (4*labels)**4)


if __name__ == "__main__":
    intervals()
    profiles()
    for depth in range(4):
        tree(depth)
