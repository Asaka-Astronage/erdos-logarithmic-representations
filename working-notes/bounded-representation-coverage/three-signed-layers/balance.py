"""Measure how many mixed centres hit a normal gap for two positive and two negative copies."""
from itertools import combinations, product
from cyclic import bits, digits


def trial(p, pos, neg):
    mod = p*(p-1)
    full = (1 << mod)-1
    d = digits(p)
    def rot(a, k):
        k %= mod
        return (a << k & full) | (a >> (mod-k))
    def union_shifts(values, shifts):
        out = 0
        for h in shifts:
            out |= rot(values, h)
        return out
    def sum_shifts(values):
        return {i+j for i in values for j in values}
    centres = sorted({(x+y) % mod for x in pos for y in neg})
    assert len(centres) == 4
    assert len({h % p for h in centres}) > 1 and len({h % (p-1) for h in centres}) > 1
    same = union_shifts(bits((x+y for x in d for y in d), mod), sum_shifts(pos))
    same |= union_shifts(bits((-x-y for x in d for y in d), mod), sum_shifts(neg))
    omega = full ^ same
    # Coverage and multiple coverage have separate minima over balanced colourings.
    min_uncovered = mod
    min_multiple = mod
    trials = 0
    for subset in combinations(range(len(d)), len(d)//2):
        red_ids = set(subset)
        x = [z for i,z in enumerate(d) if i in red_ids]
        y = [z for i,z in enumerate(d) if i not in red_ids]
        mixed = bits((i-j for i in x for j in y), mod)
        hit = multi = 0
        for k in centres:
            image = rot(mixed,k) & omega
            multi |= hit & image
            hit |= image
        uncovered = (omega ^ hit).bit_count()
        min_uncovered = min(min_uncovered,uncovered)
        min_multiple = min(min_multiple,multi.bit_count())
        if trials == 0:
            points = {((a+h) % mod) for a in x for h in pos}
            points |= {((-b+h) % mod) for b in y for h in neg}
            true = bits((i+j for i,j in product(points,repeat=2)), mod)
            assert (true & omega) == hit
        trials += 1
    print(p, pos, neg, 'cases',trials,'normal_gaps',omega.bit_count(),
          'min_uncovered',min_uncovered,'min_multiply_hit',min_multiple,flush=True)


if __name__ == '__main__':
    for prime in (13,17,19):
        trial(prime,(0,1),(0,3))
        trial(prime,(0,2),(1,7))
