"""Measure cut covers, carry lengths and finite translation tests."""
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
import bases as kit


def powers(limit):
    return [1 << i for i in range(max(0, limit.bit_length()))]


def ordered_sums(points):
    return Counter(x + y for x in points for y in points)


def pairs(points, total):
    return [(x, total - x) for x in sorted(points) if total - x in points]


def row_cover(points, q, offsets):
    """Symmetry allows s<=q/2. DP covers remaining targets with all distinct cut masks."""
    offsets = tuple(offsets)
    masks = {}
    for s in range(q // 2 + 1):
        mask = 0
        for i, t in enumerate(offsets):
            if any(s + u in points and q - s + t - u in points for u in range(t + 1)):
                mask |= 1 << i
        if mask:
            masks.setdefault(mask, s)
    full = (1 << len(offsets)) - 1

    @lru_cache(None)
    def solve(remaining):
        if not remaining:
            return ()
        first = remaining & -remaining
        options = []
        for mask, s in masks.items():
            if mask & first:
                tail = solve(remaining & ~mask)
                if tail is not None:
                    options.append(tuple(sorted((s,) + tail)))
        return min(options, key=lambda cuts: (len(cuts), cuts), default=None)

    answer = solve(full)
    # Independent check using a literal feasibility test on sorted ordered endpoints.
    allowed = [{s for x, _ in pairs(points, q + t)
                for s in range(max(0, x - t), min(q // 2, x) + 1)} for t in offsets]
    if answer is None:
        assert any(not choices for choices in allowed)
    else:
        assert all(set(answer) & choices for choices in allowed)
        if len(answer) > 1:
            # At these sizes the optimum is small; verify the lower bound independently.
            candidates = sorted(set.union(*allowed))
            assert all(any(not choices.intersection(trial) for choices in allowed)
                       for trial in combinations(candidates, len(answer) - 1))
    return answer, allowed


def split_tests(points, last):
    """Check every eligible ordered pair, including its inherited support bound."""
    count = 0
    for q in powers(last):
        j = q.bit_length() - 1
        for f in range(j + 1):
            block = q >> f
            for t in range(min(block, last - q + 1)):
                for x, y in pairs(points, q + t):
                    if (x | y).bit_count() > f:
                        continue
                    u, v = x % block, y % block
                    assert u + v == t and x // block + y // block == 1 << f
                    assert (u | v).bit_count() <= f
                    count += 1
    return count


def two_copy_tests(points, reps):
    """All finite differences, splitting their lower endpoints into disjoint-copy windows."""
    tests = biggest = 0
    for d in sorted({b - a for a, b in combinations(sorted(points), 2)}):
        endpoints = sorted(x for x in points if x + d in points)
        for start in endpoints:
            trace = [x for x in endpoints if start <= x < start + d]
            for z, multiplicity in ordered_sums(trace).items():
                assert reps[z + d] >= 2 * multiplicity
                tests += 1
                biggest = max(biggest, 2 * multiplicity)
    return tests, biggest


def finite_descent(points, last):
    """Equal traces on a finite prefix give simultaneous transfer for all lower targets."""
    checked = 0
    nonempty = 0
    for f in range(last.bit_length()):
        for q, qq in combinations([q for q in powers(last) if q >= 1 << f], 2):
            block, block2 = q >> f, qq >> f
            for m in (0, 1, 3, 7):
                if m >= block or qq + m > last or block2 - block <= m:
                    continue
                def signature(b):
                    return tuple(frozenset(u for u in range(m + 1) if h*b + u in points)
                                 for h in range((1 << f) + 1))
                rows = signature(block)
                if rows != signature(block2):
                    continue
                checked += 1
                survived = set()
                for h, left in enumerate(rows):
                    right = rows[(1 << f) - h]
                    for u in left:
                        for v in right:
                            if u + v <= m and (u | v).bit_count() <= f:
                                survived.add(u + v)
                # On this stabilized finite interval all eligible high targets must survive.
                for high in (q, qq):
                    for t in range(m + 1):
                        if any((x | y).bit_count() <= f for x, y in pairs(points, high + t)):
                            assert t in survived
                            nonempty += 1
    return checked, nonempty


def singleton_menus(points, positions):
    """Exact finite version of (4) for k=2, one cut per position."""
    def extend(cuts):
        if len(cuts) == len(positions):
            return cuts
        q = positions[len(cuts)]
        for s in range(q + 1):
            if all(s + a in points and q - s + p - a in points
                   for p, a in zip(positions, cuts)):
                answer = extend(cuts + (s,))
                if answer is not None:
                    return answer
        return None

    return extend(())


def catalogue(name, data, last, cap):
    a = set(data)
    reps = ordered_sums(a)
    assert all(reps[n] for n in range(1, last + 1))
    if cap is not None:
        assert max(reps.values()) <= cap
    rows = []
    for q in powers(last):
        offsets = powers(min(q - 1, last - q))
        if not offsets:
            continue
        cuts, allowed = row_cover(a, q, offsets)
        assert cuts is not None
        rows.append((len(cuts), len(offsets), q, offsets, cuts, allowed))
    size, _, q, offsets, cuts, allowed = max(rows, key=lambda row: row[:3])
    profile = max(kit.carry_profile(data, n)[0] for n in range(1, last + 1))
    print(name, "N", last, "R", max(reps.values()), "max shortest carry", profile,
          "row", (q, offsets, cuts), "all row costs", [(row[2], row[0]) for row in rows])
    if size > 1:
        print("  allowed folded cuts", [sorted(s) for s in allowed[:4]])
    print("  split / two-copy (checks, largest bound) / stabilized (tests, eligible targets)",
          split_tests(a, last), two_copy_tests(a, reps), finite_descent(a, last))
    positions = powers(last // 2)
    print("  singleton menus for all pairs of", positions, singleton_menus(a, positions))


def gates():
    for kind, name, data in kit.gate_worlds():
        if kind == "weights":
            # The kit returns rounded floats. Reconstruct from its defining rational formula.
            w = [Fraction(comb(2 * (i // 2), i // 2), 4 ** (i // 2)) for i in range(len(data))]
            def weights(n):
                full = sum(w[i] * w[n-i] for i in range(n + 1))
                diagonal = w[n//2] if n % 2 == 0 else 0
                off = full - diagonal**2
                return off / 2 + diagonal, off + diagonal
            values = [weights(n) for n in range(1, len(w))]
            assert w[2] == w[3] == Fraction(1, 2)
            print(name, "min cover", min(x for x, _ in values), "max r", max(y for _, y in values),
                  "cross vs diagonal", 2*w[2]*w[3], 2*w[2],
                  "support-only cuts", row_cover(set(range(len(w))), 64, (1,2,4,8))[0])
        elif kind == "N_a2b":
            a = set(data)
            native = Counter(x + 2*y for x in a for y in a)
            assert {native[n] for n in range(4097)} == {1}
            for q in (32, 64):
                high_x = q if q in a else 0
                high_y = (q - high_x) // 2
                for t in powers(q - 1):
                    assert any(x + high_x in a and (t-x) % 2 == 0 and
                               (t-x)//2 + high_y in a for x in range(t+1))
            print(name, "native range", (1, 1), "0+2(1), 1+2(0)", 2, 1)
        elif kind == "Z":
            a = set(data)
            reps = ordered_sums(a)
            assert max(reps.values()) == 2 and all(reps[n] for n in range(-30, 31))
            failures = [q for q in powers(30) if row_cover(a, q, (0,))[0] is None]
            print(name, "ordered R", max(reps.values()), "no cut at t=0", failures,
                  "first reps", pairs(a, failures[0]))
        else:
            m, data = data
            a = set(data)
            native = Counter((x+y) % m for x in a for y in a)
            assert len(native) == m
            holes = [n for n in range(m) if not pairs(a, n)]
            print(name, "modular R", max(native.values()), "integer holes", holes,
                  "example", next((x,y) for x in sorted(a) for y in sorted(a) if (x+y)%m == holes[0]))


def shell(index):
    base = 1 << index
    trim = 1 << (index // 2)
    prime = (2, 3, 5, 7)[index % 4]
    modulus = 1
    while modulus * prime <= trim // 16:
        modulus *= prime
    return base + trim, 2*base - trim, modulus


def thin_pair(n):
    j = n.bit_length() - 1
    q = 1 << j
    low, high, mod_a = shell(j - 3)
    for h in (j - 1, j):
        left, right, mod_b = shell(h)
        begin = max(5*q // 32, low, n - right)
        end = min(7*q // 32, high, n - left)
        period = mod_a * mod_b
        residue = mod_a * (n * pow(mod_a, -1, mod_b) % mod_b)
        x = begin + (residue - begin) % period
        if x <= end:
            assert x % mod_a == (n-x) % mod_b == 0
            return x, n-x
    raise AssertionError(n)


def thin_examples():
    for j in (64, 96, 128):
        q = 1 << j
        limit = 1 << (j // 4 - 10)
        offsets = powers(limit)
        # All exponents here are multiples of four. Check the spacing bound by squaring.
        assert 8 * (224 * limit)**2 < 1 << (j // 2)
        for t in offsets:
            x, y = thin_pair(q + t)
            assert x + y == q + t
        print("thin example j, certified cuts, first pair", j, len(offsets), thin_pair(q + 1))


if __name__ == "__main__":
    for args in kit.hard_instances():
        catalogue(*args)
    for args in kit.toy_class_examples():
        catalogue(*args)
    gates()
    thin_examples()
