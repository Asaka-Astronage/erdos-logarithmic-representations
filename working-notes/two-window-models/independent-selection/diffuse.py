"""Two independent reflected endpoints on rows already having three pairs."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from check import sums


def curve(p, a, shift):
    return [4*p*i + ((a*i*i+shift) % p) for i in range(p)]


def run(p):
    # The paper averages over all digit cuts. This deterministic finite search
    # only needs a witness and checks its actual multiplicities afterwards.
    best = []
    for alpha in (0, p//4, p//2):
        for beta in (0, p//4, p//2):
            base = curve(p, 1, alpha)
            moving = curve(p, 2, beta)
            diff = Counter(v-u for u in base for v in moving)
            assert max(diff.values()) <= 2
            doubles = [d for d, count in diff.items() if count == 2]
            if len(doubles) > len(best):
                best = doubles
                cuts = alpha, beta
    z = curve(p, 1, 0)
    zsum = {a+b for a, b in combinations(z, 2)}
    votes = Counter(1+c-d for d in best for c in zsum)
    t, overlaps = votes.most_common(1)[0]
    assert abs(t) <= 20*p*p
    width = 200*p*p
    cut = 10000*width
    s = 2*cut-1
    base = [cut+5*u for u in curve(p, 1, cuts[0])]
    moving = [26000*width+5*(v+t) for v in curve(p, 2, cuts[1])]
    high = set(base + moving)
    for centre in (15000, 18000, 21000):
        high.update(centre*width + 2 + 5*u for u in z)
    rows = {36000*width + 4 + 5*c for c in zsum}
    high_counts = sums(high)
    assert len(high) == 5*p and max(high_counts.values()) == 3
    assert all(2*cut <= n < 4*cut and high_counts[n] == 3 for n in rows)
    row_anchors = {n: [y for y in base if n-s+y in high] for n in rows}
    assert max(map(len, row_anchors.values())) == 2
    pairs = [tuple(anchors) for anchors in row_anchors.values() if len(anchors) == 2]
    assert len(pairs) == len(set(pairs)) == overlaps
    # Count failures independently by adding the two actual low points.
    hits = {s-y: {x for x in (s-y+z0 for z0 in high) if x in rows} for y in base}
    assert sum(bool(hits[x] & hits[y]) for x, y in combinations(hits, 2)) == overlaps
    print(p, cuts, len(best), t, len(rows), overlaps, Fraction(2*overlaps, p*p))


if __name__ == "__main__":
    for prime in (5, 7, 11, 17, 31, 43, 67):
        run(prime)
