"""Exact enumeration of the box expectation, degeneracies and opposite vertices."""
from collections import Counter
from itertools import product
from math import comb, prod


def verify(sizes):
    grid = list(product(*(range(n) for n in sizes)))
    index = {v: 1 << i for i, v in enumerate(grid)}
    digit_pairs = product(*(product(range(n), repeat=2) for n in sizes))
    masks = Counter()
    genuine = set()
    for pairs in digit_pairs:
        mask = 0
        for v in product(*pairs):
            mask |= index[v]
        masks[mask] += 1
        if all(a != b for a,b in pairs):
            genuine.add(mask)
    weights = [prod(2*n for n in sizes[:i]) for i in range(len(sizes))]
    codes = [sum(u*w for u,w in zip(v, weights)) for v in grid]
    total, power = len(grid), 2**len(sizes)
    free = 0
    for subset in range(1 << total):
        cardinal = subset.bit_count()
        full = sum(count for mask,count in masks.items() if mask & subset == mask)
        assert full * total**power >= cardinal**power * total**2
        if not any(mask & subset == mask for mask in genuine):
            free += 1
            assert min(sizes)*cardinal**power <= len(sizes)*total**power
        else:
            points = [a for i,a in enumerate(codes) if subset >> i & 1]
            counts = Counter(a+b for a in points for b in points)
            assert max(counts.values()) >= power
    print("shape", sizes, "subsets", 1 << total, "box-free", free)


def count_words(stages, q):
    # All finite subsets, not just words of a given depth.
    by_smallest_of_top = Counter()
    for mask in range(1 << stages):
        indices = [i for i in range(stages, 0, -1) if mask >> (i-1) & 1]
        if len(indices) >= q:
            by_smallest_of_top[indices[q-1]] += 1
    for i in range(1, stages-q+2):
        assert by_smallest_of_top[i] == comb(stages-i, q-1)*2**(i-1)
    print("word distribution agrees", stages, "positions, q =", q)


if __name__ == "__main__":
    for shape in ((2,3), (3,4), (2,2,3)):
        verify(shape)
    for q in (1, 2, 3, 5):
        count_words(15, q)
