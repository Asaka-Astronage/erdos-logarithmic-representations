"""Independent threshold search using ordinary arrays of integer counts."""
from collections import Counter
from itertools import combinations, product
from prefix import search, points


def direct(cap, levels):
    # Membership at 308 already has no prefixes if the bit search is correct.
    aa, bb, ab = ([0]*617 for _ in range(3))
    ab[0] = 1
    histogram = Counter()

    def visit(n, a, b):
        histogram[n-1] += 1
        assert n <= 308
        for i, j in product(range(2), repeat=2):
            if n == 1 and i < j:
                continue
            if ab[n] + i + j not in levels:
                continue
            new_aa = [n+x for x in a] if i else []
            new_bb = [n+x for x in b] if j else []
            new_ab = Counter(([n+x for x in b] if i else []) +
                             ([n+x for x in a] if j else []) +
                             ([2*n] if i and j else []))
            if any(aa[s] >= cap for s in new_aa) or any(bb[s] >= cap for s in new_bb):
                continue
            if any(ab[s]+k > 4 for s, k in new_ab.items()):
                continue
            for s in new_aa:
                aa[s] += 1
            for s in new_bb:
                bb[s] += 1
            for s, k in new_ab.items():
                ab[s] += k
            visit(n+1, a+[n] if i else a, b+[n] if j else b)
            for s, k in new_ab.items():
                ab[s] -= k
            for s in new_bb:
                bb[s] -= 1
            for s in new_aa:
                aa[s] -= 1

    visit(1, [0], [0])
    return histogram


if __name__ == '__main__':
    for cap in range(1, 5):
        for levels in ((1,), (1, 4)):
            histogram, (n, a, b) = search(cap, levels)
            assert direct(cap, levels) == histogram
            a, b = points(a), points(b)
            mixed = Counter(x+y for x in a for y in b)
            assert max(mixed.values()) <= 4
            assert all(mixed[s] in levels for s in range(n+1))
            assert max(Counter(x+y for x,y in combinations(side,2)).most_common(1)[0][1]
                       for side in (a,b)) <= cap
            print('cap',cap,'levels',levels,'last',n,'nodes',sum(histogram.values()),
                  'at_last',histogram[n])
            if cap == 4 and len(levels) == 2:
                print('A', a, 'B', b)
