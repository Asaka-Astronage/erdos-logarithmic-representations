"""Small checks of the finite-to-infinite comparison, using actual integer sums."""
from collections import Counter
from itertools import combinations


def sums(points):
    return Counter(a+b for a in points for b in points)


def check(p):
    m = p*p
    squares = {x*x % p for x in range(p)}
    w = next(g for g in range(1, p) if g not in squares
             and (g+1) % p and (g+3) % p and (3*g+1) % p)
    curves = (1, w, 2*w*pow(1+w, -1, p) % p)
    digits = {x + p*((g*x*x + s) % p) for g in curves for s in (-1, 0)
              for x in range(p)}
    modular = Counter()
    carry = {}
    for n, count in sums(digits).items():
        modular[n % m] += count
        carry[n % m] = n // m
    assert len(carry) == m and max(modular.values()) <= 144
    assert max(Counter(d // p for d in digits).values()) <= 12
    old = {0, 2, 5}
    max_mixed = max_global = 0
    for k in range(1, 7):
        for T in combinations(range(6), k):
            heights = sums(T)
            block = {p+d+m*h for d in digits for h in T}
            block_sums = sums(block)
            mixed = Counter(a+b for a in old for b in block)
            covered = {2*p + (h+e)*m + u for h in heights if h <= 5
                       for u, e in carry.items()}
            assert len(covered) == m*sum(h <= 5 for h in heights)
            assert covered <= block_sums.keys() and max(covered, default=-1) < 2*p+7*m
            assert max(block_sums.values()) <= max(modular.values())*max(heights.values())
            assert max(mixed.values()) <= 24
            actual = sums(block | old)
            assert max(actual.values()) <= 144*max(heights.values())+48
            max_mixed = max(max_mixed, max(mixed.values()))
            max_global = max(max_global, max(actual.values()))
    print("p", p, "digits", len(digits), "max modular", max(modular.values()),
          "max mixed (one order)", max_mixed, "max global", max_global, "63 height masks")


if __name__ == "__main__":
    for p in (13, 17):
        check(p)
