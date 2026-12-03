"""Enumerate the clean binary-state cycles of finite ordinary integer tiles."""
from collections import Counter
from functools import lru_cache
from math import lcm
from random import Random


def zeros_at_root(poly, divisor):
    """Use ordinary integer long division, with constant coefficients first."""
    rem = list(poly)
    quotient = [0] * max(0, len(poly) - len(divisor) + 1)
    while len(rem) >= len(divisor):
        offset = len(rem) - len(divisor)
        value = rem[-1]
        quotient[offset] = value
        for j, coef in enumerate(divisor):
            rem[j + offset] -= value * coef
        assert rem.pop() == 0
    return quotient, not any(rem)


@lru_cache(None)
def cyclotomic(n):
    poly = [-1] + [0] * (n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly, exact = zeros_at_root(poly, cyclotomic(d))
            assert exact
    return tuple(poly)


def state_cycles(a):
    t = a[-1]
    states = 1 << t
    to = {}
    for mask in range(states):
        value = 1 - sum((mask >> (j-1)) & 1 for j in a if j)
        if value in (0, 1):
            to[mask] = ((mask << 1) + value) % states
    assert len(set(to.values())) == len(to)
    done = set()
    cycles = []
    for mask in range(states):
        here = {}
        while mask in to and mask not in done and mask not in here:
            here[mask] = len(here)
            mask = to[mask]
        if mask in here:
            cycle = list(here)[here[mask]:]
            cycles.append(tuple(state & 1 for state in cycle))
        done.update(here)
    return cycles


def main():
    rng = Random(12260729)
    stats = Counter()
    for t in range(1, 10):
        for mask in range(1 << (t-1)):
            a = [0] + [j for j in range(1,t) if mask >> (j-1) & 1] + [t]
            poly = [int(i in a) for i in range(t+1)]
            period = 1
            for n in range(2, 2*t*t+1):
                phi = cyclotomic(n)
                if len(phi) <= len(poly) and zeros_at_root(poly, phi)[1]:
                    period = lcm(period, n)
            cycles = state_cycles(a)
            if cycles:
                stats['tiling masks'] += 1
                assert period % len(a) == 0
            stats['finite masks'] += 1
            for word in cycles:
                r = len(word)
                assert period % r == 0
                assert all(sum(word[(i-j) % r] for j in a) == 1 for i in range(r))
                stats['periodic complements up to shift'] += 1
            # Generate clean intervals from independent cycles with arbitrary broken sites.
            if cycles:
                cuts = {32, 67, 68, 103}
                w = rng.choice(cycles)
                b = set()
                for i in range(145):
                    if i in cuts:
                        if rng.randrange(2): b.add(i)
                        w = rng.choice(cycles)
                    elif w[i % len(w)]: b.add(i)
                bad = {i for i in range(t,145) if sum(i-j in b for j in a) != 1}
                assert all(any(i-t <= s <= i for s in cuts) for i in bad)
                stats['piecewise complement interiors'] += 145-t
    print(dict(stats))


if __name__ == '__main__':
    main()
