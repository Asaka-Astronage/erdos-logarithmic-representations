"""Exact prefix enumeration for two sets with bounded restricted self-sums."""
from collections import Counter


def add_layer(layers, mask):
    """Layer j records counts at least j+1. Add 1 on each bit of mask."""
    if layers[-1] & mask:
        return None
    return (layers[0] | mask,) + tuple(
        layers[i] | (layers[i - 1] & mask) for i in range(1, len(layers))
    )


def search(cap=4, levels=(1, 4), stop=None):
    empty = (0,) * cap
    counts = Counter()
    best = (0, 1, 1)

    def visit(n, a, b, aa, bb, ab):
        nonlocal best
        counts[n - 1] += 1
        if n - 1 > best[0]:
            best = n - 1, a, b
        if stop is not None and n > stop:
            return
        k = sum((layer >> n) & 1 for layer in ab)
        for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)):
            if n == 1 and i < j:  # identify the two orders of the factors
                continue
            if k + i + j not in levels:
                continue
            la = add_layer(aa, a << n) if i else aa
            lb = add_layer(bb, b << n) if j else bb
            if la is None or lb is None:
                continue
            lm = add_layer(ab, b << n) if i else ab
            if lm is None:
                continue
            new_a = a | (i << n)
            if j:
                lm = add_layer(lm, new_a << n)
                if lm is None:
                    continue
            visit(n + 1, new_a, b | (j << n), la, lb, lm)

    visit(1, 1, 1, empty, empty, (1, 0, 0, 0))
    return counts, best


def points(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


if __name__ == '__main__':
    for cap in (1, 2, 3, 4):
        for levels in ((1,), (1, 4)):
            counts, (last, a, b) = search(cap, levels)
            print(cap, levels, last, sum(counts.values()), counts[last], points(a), points(b), flush=True)
