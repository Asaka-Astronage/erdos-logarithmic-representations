"""Check the product-measure variance and unique-representation identities exactly."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod
from random import Random


def verify(weights, targets, threshold):
    size = len(weights)
    den = 4**size
    patterns = []
    for a, b in combinations_with_replacement(range(size), 2):
        if a+b not in targets:
            continue
        v = Fraction(weights[a], 4)
        if a != b:
            v *= Fraction(weights[b], 4)
        patterns.append((a+b, 1 << a | 1 << b, v))
    chosen = {n for n in targets
              if all(v <= threshold for s, pair, v in patterns if s == n)}
    weights_by_mask = []
    lost = []
    only = []
    for mask in range(1 << size):
        wt = prod(w if mask & 1 << a else 4-w for a, w in enumerate(weights))
        weights_by_mask.append(wt)
        present = {n: [] for n in chosen}
        for n, pair, v in patterns:
            if n in present and pair & mask == pair:
                present[n].append(pair)
        lost.append(sum(not pairs for pairs in present.values()))
        only.append(sum(pairs[0].bit_count() for pairs in present.values() if len(pairs)==1))
    mean = Fraction(sum(w*z for w,z in zip(weights_by_mask,lost)), den)
    second = Fraction(sum(w*z*z for w,z in zip(weights_by_mask,lost)), den)
    mass = Fraction(sum(w*z for w,z in zip(weights_by_mask,only)), den)
    var_bound = sensitive = Fraction()
    partner_bound = 1 + max((sum(Fraction(w,4) for b,w in enumerate(weights) if a != b and a+b in chosen) for a in range(size)), default=0)
    for a, w in enumerate(weights):
        for mask in range(1 << size):
            if mask & 1 << a or w in (0, 4):
                continue
            others = weights_by_mask[mask] // (4-w)
            diff = lost[mask]-lost[mask | 1 << a]
            var_bound += Fraction(w*(4-w)*others*diff**2, 4*den)
        if w:
            sensitive += Fraction(sum(wt*(lost[mask ^ 1 << a]-lost[mask])
                                      for mask, wt in enumerate(weights_by_mask) if mask & 1 << a), den)
    assert second-mean**2 <= var_bound
    assert mass == sensitive
    assert var_bound <= (1+partner_bound)*sensitive
    means = []
    predicted = Fraction()
    for n in chosen:
        ps = [v for s,pair,v in patterns if s == n]
        predicted += prod(1-v for v in ps)
        means.append(sum(ps))
    assert mean == predicted
    assert mass*(1-threshold) <= 2*max(means,default=0)*mean
    return len(chosen), mean > 0 and second > mean**2


if __name__ == '__main__':
    rng = Random(20261201)
    tests = addresses = varying = 0
    for size in range(4, 10):
        for trial in range(10):
            weights = [rng.randrange(5) for _ in range(size)]
            targets = {n for n in range(2*size-1) if rng.randrange(5)}
            for tau in [Fraction(1,4),Fraction(1,8),Fraction(1,2)]:
                n, v = verify(weights,targets,1-tau)
                tests += 1
                addresses += n
                varying += v
    print(f"Product models / target sets: {tests}; retained target addresses: {addresses}; nonconstant hole counts: {varying}")
    print("Exact miss products, Bernoulli variance bound, and deletion / unique-witness identity: all matched")
