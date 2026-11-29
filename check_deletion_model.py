"""Small reproducible checks for the deletion and repair arguments. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def ordered_counts(points):
    counts = Counter()
    values = sorted(points)
    for i, a in enumerate(values):
        counts[2 * a] += 1
        for b in values[i + 1:]:
            counts[a + b] += 2
    return counts


def chen_points(digits):
    """Positive translate of the first two complementary binary digit classes."""
    even = {0}
    for j in range(digits):
        even |= {x + 4**j for x in even}
    return {x + 1 for x in even} | {2 * x + 1 for x in even}


def trim_unordered(points, cap):
    active = set(points)
    edges = defaultdict(list)
    values = sorted(points)
    for i, a in enumerate(values):
        for b in values[i:]:
            edges[a + b].append((a, b))
    counts = {n: len(pairs) for n, pairs in edges.items()}
    scores = Counter()
    for n, pairs in edges.items():
        if counts[n] > cap:
            for a, b in pairs:
                scores[a] += 1
                if b != a:
                    scores[b] += 1
    # Each score counts the overfull sums at which this integer is an endpoint.
    while active:
        victim = max(active, key=lambda a: (scores[a], -a))
        if scores[victim] == 0:
            break
        active.remove(victim)
        for b in active | {victim}:
            n = victim + b
            old = counts[n]
            counts[n] = old - 1
            if old <= cap:
                continue
            if b != victim:
                scores[b] -= 1
            if old == cap + 1:
                for u, v in edges[n]:
                    if u in active and v in active:
                        scores[u] -= 1
                        if u != v:
                            scores[v] -= 1
    actual = ordered_counts(active)
    for n, u in counts.items():
        assert actual[n] == 2 * u - (n % 2 == 0 and n // 2 in active)
    assert max(counts.values()) <= cap
    return active


def finite_repair(digits, cap=4):
    x = 4**digits
    points = chen_points(digits)
    before = ordered_counts(points)
    assert all(before[n] for n in range(2, x + 1))
    core = trim_unordered(points, cap)
    counts = ordered_counts(core)
    holes = [n for n in range(2, x + 1) if not counts[n]]
    minimum = 0
    while len(core) * minimum + comb(minimum + 1, 2) < len(holes):
        minimum += 1
    # Test the finite absorber only on a predeclared subset of real holes in one band.
    rng = Random(49000 + digits)
    band = x // 2
    in_band = [n for n in holes if band <= n < x]
    candidates = sorted(rng.sample(in_band, min(len(in_band), int(band**0.35))))
    gadgets = []
    for n in candidates:
        u = rng.randrange((n + 2) // 3, n // 2 + 1)
        gadgets.append((u, n - u))
    repair = {v for pair in gadgets for v in pair}
    after = ordered_counts(core | repair)
    assert all(after[n] > 0 for n in candidates)
    extra = max(after[n] - counts[n] for n in after)
    return (x, len(points), max(before.values()), len(core), max(counts.values()),
            len(holes), minimum, len(candidates), len(repair - core), extra,
            sum(after[n] == 0 for n in range(2, x + 1)))


def four_corner_check():
    """Enumerate all final shifts affecting one rectangle with separate partner rows."""
    p = 5
    plane = list(product(range(p), repeat=2))
    rng = Random(1902)
    old = sorted(rng.sample(plane, 17))
    rows = sorted(rng.sample(plane, 19))
    tails = {i: (rng.randrange(p), rng.randrange(p)) for i in old}
    lists = defaultdict(list)
    for i in old:
        for s in rows:
            w = tuple((a + b) % p for a, b in zip(i, s))
            lists[w].append((i, s))
    partner = {}
    for pairs in lists.values():
        rng.shuffle(pairs)
        for a, b in zip(pairs[::2], pairs[1::2]):
            partner[a], partner[b] = b, a
    for i, j in combinations(old, 2):
        for s, t in combinations(rows, 2):
            roots = [(i, s, 0), (i, t, 1), (j, s, 0), (j, t, 1)]
            if not all((point, row) in partner for point, row, _ in roots):
                continue
            neighbors = [partner[point, row][1] for point, row, _ in roots]
            if len({s, t, *neighbors}) != 6:
                continue
            variables = [s, t, *neighbors]
            tests = []
            for point, row, x in roots:
                other, other_row = partner[point, row]
                a, b = tails[point]
                c, d = tails[other]
                shift = (b + x*x - d - (a + x - c)**2) % p
                tests.append((variables.index(row), variables.index(other_row), shift))
            cases, hits, joint, centered = 0, [0] * 4, 0, 0
            for shifts in product(range(p), repeat=6):
                cases += 1
                weight = 1
                indicators = []
                for k, (anchor, other, difference) in enumerate(tests):
                    hit = (shifts[other] - shifts[anchor]) % p == difference
                    hits[k] += hit
                    indicators.append(hit)
                    weight *= p * int(hit) - 1
                centered += weight
                joint += all(indicators)
            assert hits == [cases // p] * 4
            assert joint == cases // p**4 and centered == 0
            return cases, hits, joint, centered
    raise AssertionError("No rectangle with disjoint partner rows")


def encode(digits, p):
    value = 0
    for digit in reversed(digits):
        value = p * value + digit
    return value


def projection_and_conflicts():
    rng = Random(271828)
    p = 3
    space = list(product(range(p), repeat=3))
    old = rng.sample(space, 11)
    weights = Counter(tuple((x - y) % p for x, y in zip(a, b))
                      for a in old for b in old)
    # One representative for each possible one-dimensional kernel in F_3^3.
    lines = [v for v in space if any(v) and next(x for x in v if x) == 1]
    total_variance = 0
    for direction in lines:
        masses = Counter()
        for v, w in weights.items():
            coset = min(tuple((x + k * y) % p for x, y in zip(v, direction))
                        for k in range(p))
            masses[coset] += w
        total_variance += sum(z*z for z in masses.values()) - Fraction(len(old)**4, 9)
    energy = sum(z*z for z in weights.values())
    mean_variance = total_variance / len(lines)
    assert mean_variance == energy + Fraction(len(old)**4 - energy, 13) - Fraction(len(old)**4, 9)
    assert mean_variance <= energy

    # Independently enumerate both sides of (10), the forbidden edges, and (9).
    p = 5
    plane = list(product(range(p), repeat=2))
    rows = sorted(rng.sample(plane, 16))
    origins = sorted(rng.sample(plane, 11))
    mult = Counter(origins + rng.sample(origins, 3))

    def op(a, b, sign):
        return ((a[0] + sign * b[0]) % p, (a[1] + sign * b[1]) % p)

    g, gp, f = Counter(), Counter(), Counter()
    lists = defaultdict(list)
    for i in origins:
        for j in origins:
            g[op(i, j, -1)] += mult[i] * mult[j]
        for s in rows:
            f[op(i, s, -1)] += mult[i]
            lists[op(i, s, 1)].append((i, s))
    for s in rows:
        for t in rows:
            gp[op(s, t, -1)] += 1
    mean_f = Fraction(sum(mult.values()) * len(rows), len(plane))
    mean_g = Fraction(sum(mult.values())**2, len(plane))
    assert sum((f[z] - mean_f)**2 for z in plane) == sum((g[z] - mean_g) * gp[z] for z in plane)
    cutoff = 10
    bad_g = bad_f = grouped = 0
    by_origin, by_row = Counter(), Counter()
    for items in lists.values():
        colors = []
        for i, s in items:
            for j, t in items:
                if (i, s) != (j, t):
                    bad_g += g[op(s, t, -1)] > cutoff
                    bad_f += f[op(i, t, -1)] > cutoff
            for color in colors:
                if all(g[op(s, t, -1)] <= cutoff and f[op(i, t, -1)] <= cutoff
                       for j, t in color):
                    break
            else:
                color = []
                colors.append(color)
            color.append((i, s))
        for color in colors:
            for start in range(0, len(color) - 1, 2):
                (i, s), (j, t) = color[start:start + 2]
                by_origin[i, t] += 1
                by_origin[j, s] += 1
                by_row[s, t] += 1
                by_row[t, s] += 1
                grouped += 2
    assert 0 < bad_g <= sum(g[z] * gp[z] for z in plane if g[z] > cutoff)
    assert 0 < bad_f <= sum(f[z]**2 for z in plane if f[z] > cutoff)
    assert grouped and max(by_origin.values()) <= cutoff and max(by_row.values()) <= cutoff
    return (len(lines), str(mean_variance), energy, bad_g, bad_f, grouped,
            max(by_origin.values()), max(by_row.values()))


def reduced_carry_check(p=23, q=11):
    """Two-plane raw branches, one old copy and one wrapped new copy."""
    modulus = p**4
    rng = Random(810201)
    old_values = [q**4 + encode((t, t*t % q, u, (u*u + t) % q), q)
                  for t in range(q) for u in range(q)]
    shifts = [rng.randrange(p) for _ in range(p)]
    new_digits = [(s, s*s % p, x, (x*x + shifts[s]) % p)
                  for s in range(p) for x in range(p)]
    correction = -(p + p**2 + p**3)
    new_values = [modulus + (encode(z, p) + correction) % modulus for z in new_digits]
    assert len(set(new_values)) == p**2 and len(set(old_values)) == q**2
    sums = defaultdict(Counter)
    for a in old_values:
        digits = [(a // p**j) % p for j in range(4)]
        for z, b in zip(new_digits, new_values):
            target = tuple((u + v) % p for u, v in zip(digits, z))
            sums[target][a + b] += 1
    split = max(map(len, sums.values()))
    assert split <= 2**5
    total = sum(sum(c.values()) for c in sums.values())
    assert total == p**2 * q**2
    for c in sums.values():
        assert len(c) * max(c.values()) >= sum(c.values())
    return total, len(sums), split, max(sum(c.values()) for c in sums.values())


def greedy_external_repair(stage, core, targets, modulus, cap):
    active = set(core)
    counts = ordered_counts(active)
    holes = {n for n in targets if not counts[n]}
    while holes:
        n = min(holes)
        best = None
        for x in sorted(active):
            y = n - x
            if y in stage or y in active or not modulus <= y < 3 * modulus:
                continue
            if counts[2 * y] + 1 > cap or any(counts[y + t] + 2 > cap for t in active):
                continue
            covered = {h for h in holes if h - y in active or h == 2 * y}
            rank = (-len(covered), y)
            if best is None or rank < best[0]:
                best = (rank, y, covered)
        if best is None:
            break
        _, y, covered = best
        for t in active:
            counts[t + y] += 2
        counts[2 * y] += 1
        active.add(y)
        holes.difference_update(covered)
    assert counts == ordered_counts(active)
    assert holes == {n for n in targets if counts[n] == 0}
    return len(active - core), len(holes), max(counts.values())


def finite_switch(digits=8):
    core = trim_unordered(chen_points(digits), 4)
    a = min(x for x in core if x + 1 not in core)
    other = (core - {a}) | {a + 1}
    union = core | other
    values = sorted(union)
    clusters = 1 + sum(y - x > 1 for x, y in zip(values, values[1:]))
    before, after = ordered_counts(core), ordered_counts(other)
    changed = before.keys() | after.keys()
    up = sum(after[n] > before[n] for n in changed)
    down = sum(after[n] < before[n] for n in changed)
    assert up >= clusters and down >= clusters
    assert max(ordered_counts(union).values()) <= max(before.values()) + 2
    return len(core), a, a + 1, clusters, up, down


def repair_whole_stage_window(p, cap=12):
    """One prime, one plane, carry correction and two heights from the L construction."""
    modulus = p * p
    forbidden = {p - 1, p - 3, -pow(3, -1, p) % p}
    omega = next(w for w in range(2, p)
                 if pow(w, (p - 1) // 2, p) == p - 1 and w not in forbidden)
    coeffs = {1, omega, 2 * omega * pow(1 + omega, -1, p) % p}
    raw = {x + p * (a * x * x % p) for a in coeffs for x in range(p)}
    residues = raw | {(v - p) % modulus for v in raw}
    stage = {modulus * (1 + h) + v for h in (0, 1) for v in residues}
    targets = range(3 * modulus, 5 * modulus)
    original = ordered_counts(stage)
    assert all(original[n] for n in targets)
    core = trim_unordered(stage, cap)
    after_trim = ordered_counts(core)
    holes = [n for n in targets if not after_trim[n]]
    rng = Random(53000 + p)
    repair = set()
    for n in holes:
        left = rng.randrange((n + 2) // 3, n // 2 + 1)
        repair.update((left, n - left))
    final = ordered_counts(core | repair)
    assert all(final[n] for n in targets)
    return (p, len(targets), len(stage), len(core), len(holes), len(repair - core),
            max(original.values()), max(after_trim.values()), max(final.values()),
            greedy_external_repair(stage, core, targets, modulus, 2 * cap),
            greedy_external_repair(stage, core, targets, modulus, 2 * cap + 2))


if __name__ == "__main__":
    print("X initial max0 kept max1 holes lower_bound_added sampled new delta_max remaining")
    for m in (5, 6, 7, 8):
        print(*finite_repair(m))
    print("four-corner (cases, single hits, joint hits, centered sum)", four_corner_check())
    print("carry (pairs, group targets, max integer sums per target, max group count)",
          reduced_carry_check())
    print("projection/conflicts (kernels, variance, energy, edges G, edges F, kept, maxima)",
          projection_and_conflicts())
    print("p targets initial kept holes random_added max0 max1 random_max",
          "greedy24(added,holes,max) greedy26(added,holes,max)")
    for prime in (17, 23, 31, 43):
        print(*repair_whole_stage_window(prime))
    print("finite switch (core size, removed, added, clusters, increases, decreases)",
          finite_switch())
