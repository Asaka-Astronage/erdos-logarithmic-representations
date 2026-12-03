"""Check actual integer sums, maximum rectangle-free sizes, and the box recursion."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def convolution(points):
    return Counter(a + b for a in points for b in points)


def grid(primes):
    digits = [[2 * p * i + i * i % p for i in range(p)] for p in primes]
    weights = [prod(4 * p * p for p in primes[:j]) for j in range(len(primes))]
    return {indices: sum(w * a[i] for w, a, i in zip(weights, digits, indices))
            for indices in product(*(range(p) for p in primes))}


def rectangle_optimum(p, q):
    # Column-by-column DP; a pair of rows can be used in at most one column.
    pairs = list(combinations(range(p), 2))
    choices = []
    for mask in range(1 << p):
        used = sum(1 << t for t, (a, b) in enumerate(pairs)
                   if mask >> a & 1 and mask >> b & 1)
        choices.append((used, mask.bit_count()))
    best = {0: 0}
    for _ in range(q):
        updated = {}
        for occupied, size in best.items():
            for used, added in choices:
                if not occupied & used:
                    key = occupied | used
                    updated[key] = max(updated.get(key, 0), size + added)
        best = updated
    return max(best.values())


def check_grid(primes, old):
    box = grid(primes)
    d = max(box.values())
    new = [2 * d + a for a in box.values()]
    counts = convolution(new)
    all_counts = convolution(list(old) + new)
    k = len(primes)
    assert len(box) == len(set(new)) == prod(primes)
    assert len(counts) == prod(comb(p + 1, 2) for p in primes)
    assert max(counts.values()) == max(all_counts.values()) == 2**k
    assert min(b - a for a, b in zip(sorted(new), sorted(new)[1:])) > max(old)
    face = [2 * d + a for ix, a in box.items() if ix[0] == 0]
    assert max(convolution(face).values()) == 2**(k - 1)
    print("primes", primes, "old", old, "new points", len(new), "X", 6 * d,
          "new sums", len(counts), "global cap", max(all_counts.values()),
          "face size", len(face))
    if k == 2:
        p, q = primes
        optimum = rectangle_optimum(p, q)
        assert optimum == q + comb(p, 2)
        pairs = list(combinations(range(p), 2))
        witness = [box[i, j] for j in range(q)
                   for i in (pairs[j] if j < len(pairs) else (0,))]
        assert len(witness) == optimum and max(convolution(witness).values()) == 2
        print("cap 3 maximum subset", optimum)
    return box


def check_tiny_cube():
    # Exactly enumerate point subsets; coordinate restrictions keep a small test.
    cube = {ix: a for ix, a in grid((3, 3, 3)).items()
            if ix[0] < 2 and ix[1] < 2}
    items = list(cube.items())
    boxes = [{(i, j, v) for i, j, v in product(range(2), range(2), vs)}
             for vs in combinations(range(3), 2)]
    optimum = 0
    for mask in range(1 << len(items)):
        ix = {ind for j, (ind, _) in enumerate(items) if mask >> j & 1}
        has_box = any(b <= ix for b in boxes)
        peak = max(convolution([cube[ind] for ind in ix]).values(), default=0)
        assert (peak == 8) == has_box
        if not has_box:
            optimum = max(optimum, len(ix))
    print("cube (2,2,3) subsets", 1 << len(items), "cap 7 maximum subset", optimum)


if __name__ == "__main__":
    for axes in ((3, 11), (5, 29), (3, 5, 7), (3, 3, 3, 3)):
        check_grid(axes, (0, 1))
    check_tiny_cube()
