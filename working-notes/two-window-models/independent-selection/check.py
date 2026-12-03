"""Integer pair checks for the three rows and for the common-anchor table."""
from collections import Counter
from itertools import combinations, product
from math import comb


def sums(points):
    return Counter(x + y for x, y in combinations(sorted(points), 2))


def maximum(counts):
    return max(counts.values(), default=0)


def make_model(p):
    # One unit separates different outer sums by much more than two inner widths.
    offsets = [8 * (p + 2 * p * i + i * i % p) for i in range(p)]
    width = max(offsets) + 2
    cut = 1000 * width
    centres = [cut] + [j * width for j in (2100, 2240, 2510)]
    outer = sorted(a + b for i, a in enumerate(centres) for b in centres[i:])
    assert min(b - a for a, b in zip(outer, outer[1:])) > 4 * width
    base = {cut + z for z in offsets}
    high = base.copy()
    for t, centre in enumerate(centres[1:]):
        retained = [z for j, z in enumerate(offsets) if j % 3 != t]
        helpers = [offsets[j] for j in range(3) if j != t]
        high.update(centre + 1 + z for z in retained)
        high.update(centre - z for z in helpers)
    return cut, base, high, [cut + t for t in centres[1:]]


def four_on_one():
    for p in (5, 7, 11, 17, 31, 43):
        cut, base, high, rows = make_model(p)
        s = 2 * cut - 1
        high_pairs = sums(high)
        assert maximum(high_pairs) == 2 and all(high_pairs[n] == 2 for n in rows)
        assert base == {y for y in high if 0 <= s - y < cut}
        masks = {s-y: tuple(n for n in rows if n-(s-y) in high) for y in base}
        assert all(len(mask) == 2 for mask in masks.values())
        counts = Counter()
        for low in combinations(masks, 4):
            loads = Counter(n for x in low for n in masks[x])
            counts[max(loads.values())] += 1
            if p <= 11:
                result = sums(high.union(low))
                assert result[s] == 4
                assert max(result[n] for n in rows) == 2 + max(loads.values())
        assert counts[2] == 0 and sum(counts.values()) == comb(p, 4)
        hit = [sum(n in mask for mask in masks.values()) for n in rows]
        gap = min(b-a for a, b in zip(sorted(high), sorted(high)[1:]))
        print("four", p, cut, len(high), gap, hit, sorted(counts.items()))


def multicolour(p, colours, k=3):
    # Three distinct adjacent requirements. Each row assigns three disjoint
    # classes to them. Rows are far apart. Negative offsets plant two old pairs.
    from itertools import permutations
    offsets = [8 * (p + 2 * p * j + j * j % p) for j in range(p)]
    width = max(offsets) + 8
    patterns = [(indices, pattern) for indices in combinations(range(1, k+1), 3)
                for pattern in permutations(range(colours), 3)]
    # Sidon centres in the upper band; sums of one and two upper centres separate.
    m = len(patterns)
    tags = [12 * width * (j + 2*m*j*j) for j in range(m)]
    cut = 100 * (tags[-1] + 12 * width)
    high = {cut + z for z in offsets}
    base = tuple(sorted(high))
    demands = tuple(2*cut-i for i in range(1, k+1))
    rows = []
    for tag, (indices, pattern) in zip(tags, patterns):
        centre = 2*cut + cut//4 + tag
        rows.append(centre + cut)
        high.update(centre + offsets[j] + i
                    for i, colour in zip(indices, pattern)
                    for j in range(p) if j % colours == colour)
        high.update(centre - z for z in offsets[:2])
    return cut, high, base, demands, rows


def distinct_demands():
    for p, colours in ((7, 3), (11, 3), (11, 4), (17, 4)):
        cut, high, base, demands, rows = multicolour(p, colours)
        pairs = sums(high)
        assert all(pairs[n] == 2 for n in rows)
        # Precompute actual integer sum supports as bit masks, one bit per row.
        row_index = {n: j for j, n in enumerate(rows)}
        # For all rows, assign compact indexes to integer targets instead of shifting by n.
        positions = sorted({s - y + z for s in demands for y in base for z in high})
        all_index = {n: j for j, n in enumerate(positions)}
        masks = {}
        for s in demands:
            for y in base:
                x = s-y
                actual = {x+z for z in high}
                masks[x] = (sum(1 << row_index[n] for n in actual if n in row_index),
                            sum(1 << all_index[n] for n in actual))
        count_planted = count_all = 0
        for indices in product(range(p), repeat=3):
            low = [s-base[i] for s, i in zip(demands, indices)]
            a, b, c = [masks[x] for x in low]
            passed = a[0] & b[0] & c[0] == 0
            assert passed == (len({i % colours for i in indices}) <= 2)
            count_planted += passed
            passed_all = not (a[1] & b[1] & c[1])
            count_all += passed_all
            if p == 7:
                h = Counter(x+z for x in low for z in high)
                assert passed_all == (maximum(h) <= 2)
        print("distinct", p, colours, len(high), len(rows), maximum(pairs),
              p**3, count_planted, count_all)


def five_demands():
    for p in (5, 7):
        cut, high, base, demands, rows = multicolour(p, 3, 5)
        hh = sums(high)
        assert all(hh[n] == 2 for n in rows)
        targets = sorted({s-y+z for s in demands for y in base for z in high})
        lookup = {n: i for i, n in enumerate(targets)}
        marked = sum(1 << lookup[n] for n in rows)
        masks = {(s, y): sum(1 << lookup[s-y+z] for z in high)
                 for s in demands for y in base}
        ok_rows = ok_all = 0
        for indices in product(range(p), repeat=5):
            once = twice = three = 0
            for s, i in zip(demands, indices):
                mask = masks[s, base[i]]
                three |= twice & mask
                twice |= once & mask
                once |= mask
            assert (not (three & marked)) == (len({i % 3 for i in indices}) <= 2)
            ok_rows += not (three & marked)
            ok_all += not three
        print("five", p, len(high), len(rows), maximum(hh), p**5, ok_rows, ok_all)


def shared_pair_check():
    # All subsets in a small integer interval: compare a pair of equal anchors
    # and an independent singleton to the row dot product, as integers.
    total = nonzero = 0
    for mask in range(1, 1 << 10):
        yset = {j for j in range(10) if mask >> j & 1}
        base = sorted(y for y in yset if y < 4)
        if not base:
            continue
        for s1, s2, s3 in ((11, 12, 13), (11, 13, 15)):
            rows = range(14, 26)
            pair, single = Counter(), Counter()
            for n in rows:
                pair[n] = sum(n-s1+y in yset and n-s2+y in yset for y in base)
                single[n] = sum(n-s3+y in yset for y in base)
            direct = sum(1 for y, z in product(base, repeat=2) for n in rows
                         if n-s1+y in yset and n-s2+y in yset and n-s3+z in yset)
            assert direct == sum(pair[n]*single[n] for n in rows)
            small = {z for z in yset if z+s1-s2 in yset}
            ordered_bound = 2*maximum(sums(yset))+1
            assert sum(v*v for v in pair.values()) <= ordered_bound*len(small)*len(base)
            total += 1
            nonzero += direct > 0
    print("shared", total, nonzero)


if __name__ == "__main__":
    shared_pair_check()
    four_on_one()
    distinct_demands()
    five_demands()
