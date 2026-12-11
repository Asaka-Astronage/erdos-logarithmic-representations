"""Finite checks for REPORT.md. Run with the project interpreter and -B."""
from collections import Counter
from itertools import product
from math import exp, log, prod
from random import Random


def encode(word, radices):
    out = 0
    for digit, radix in reversed(list(zip(word, radices))):
        out = out * radix + digit
    return out


def check_tree_and_carries():
    rng = Random(61)
    radices = (5, 5, 5, 7, 7, 7)
    modulus = prod(radices)
    weights = [prod(radices[:i]) for i in range(len(radices) + 1)]
    root = rng.sample(list(product(range(5), repeat=3)), 7)
    rows = {s: rng.sample(list(product(range(7), repeat=3)), 8) for s in root}
    leaves = [s + x for s in root for x in rows[s]]
    # An invertible shear within each prime's coordinates, before encoding.
    def transform(u):
        a, b, c, d, e, f = u
        return ((a + b) % 5, b, c, (d + f) % 7, e, f)

    words = [transform(u) for u in leaves]
    base = {u: encode(u, radices) for u in words}
    corrections = {-sum(c * w for c, w in zip(cs, weights[1:-1]))
                   for cs in product(range(3), repeat=len(radices) - 1)}
    reduced = {(x + c) % modulus for x in base.values() for c in corrections}
    counts = Counter()
    certificates = set()
    crossed = overflowed = 0
    for x, y, z in product(words, repeat=3):
        totals = [sum(column) for column in zip(x, y, z)]
        target = tuple(t % p for t, p in zip(totals, radices))
        raw = [t // p for t, p in zip(totals, radices)]
        target_code = encode(target, radices)
        value = 5 * modulus + target_code
        corrected = (base[x] - sum(h * w for h, w in zip(raw, weights[1:]))) % modulus
        assert corrected in reduced
        height, residue = divmod(value - (3 * modulus + corrected + base[y] + base[z]), modulus)
        assert residue == 0 and 0 <= height <= 2
        # Together these three numbers identify the ordered integer image.
        certificates.add((value, base[y], base[z]))
        counts[target] += 1
        crossed += raw[2] > 0
        overflowed += raw[-1] > 0

    assert len(certificates) == sum(counts.values()) == len(words) ** 3
    assert crossed and overflowed
    peak = max(counts.values())

    def peak_mod(points, prime):
        sums = (tuple(sum(col) % prime for col in zip(*triple))
                for triple in product(points, repeat=3))
        return max(Counter(sums).values())

    assert peak * modulus >= len(words) ** 3
    assert peak * 7 ** 3 >= peak_mod(root, 5) * 8 ** 3
    assert peak >= max(peak_mod(row, 7) for row in rows.values())
    print(f"unequal-radix tree: {len(words)} words, {len(certificates)} ordered images, "
          f"vector peak {peak}, {crossed} inter-row excesses, {overflowed} top excesses")


def check_conditional_moment():
    # All last-level shift assignments on a small additive group.
    p = 5
    parents = (0, 1, 2)
    child = (0, 1, 3)
    row = Counter(sum(t) % p for t in product(child, repeat=3))
    theta = 0.015
    tested = 0
    for first in range(p):
        tuples = [t for t in product(parents, repeat=3) if sum(t) % p == first]
        colors = []
        for t in tuples:
            for used in colors:
                if used.isdisjoint(t):
                    used.update(t)
                    break
            else:
                colors.append(set(t))
        chi = len(colors)
        rhs = len(tuples) * log(sum(exp(chi * theta * row[y]) for y in range(p)) / p) / chi
        for target in range(p):
            samples = []
            for shifts in product(range(p), repeat=len(parents)):
                count = sum(row[(target - sum(shifts[i] for i in t)) % p] for t in tuples)
                samples.append(exp(theta * count))
            assert log(sum(samples) / len(samples)) <= rhs + 1e-10
            tested += 1
    print(f"conditional exponential bound: all {tested} targets, all {p ** len(parents)} shift tables")


def check_offsets():
    cap = 4095
    allowed = {0}
    for n in range(1, cap + 1):
        parts = [sum((n & (1 << i)) for i in range(j, n.bit_length(), 3)) for j in range(3)]
        assert sum(parts) == n and all(x <= n for x in parts)
        allowed.update(parts)
    # Four free bits for each class. Zero is the only overlap.
    assert len(allowed) == 1 + 3 * (2 ** 4 - 1)
    print(f"binary offsets: all gaps 0..{cap}, {len(allowed)} distinct offsets")


def counts(points, slots):
    hist = Counter({0: 1})
    for _ in range(slots):
        updated = Counter()
        for value, mult in hist.items():
            for x in points:
                updated[value + x] += mult
        hist = updated
    return hist


def check_planted_block():
    rng = Random(20261211)
    n = 10 ** 6
    core = set(rng.sample(range(1, n), 65))
    targets = rng.sample(range(n, 2 * n + 1), 19)
    patch = set()
    for target in targets:
        x, y = (rng.randint(n // 8, n // 4) for _ in range(2))
        patch.update((x, y, target - x - y))
    assert set(targets) <= counts(patch, 3).keys()
    added = []
    for slots in (2, 3):
        before = counts(core, slots)
        after = counts(core | patch, slots)
        assert sum(after.values()) == len(core | patch) ** slots
        assert all(after[t] >= w for t, w in before.items())
        added.append(max(w - before[t] for t, w in after.items()))
    print(f"one planted block: {len(targets)} prescribed sums, {len(patch)} patch points, "
          f"observed maximum increments {added} at orders 2 and 3")


def check_thinning_graph():
    modulus = 17
    base = tuple(range(7))
    pair = {sum(t) % modulus for t in product(base, repeat=2)}
    witnesses = [set() for _ in range(modulus)]
    for triple in product(base, repeat=3):
        witnesses[sum(triple) % modulus].add(frozenset(triple))
    vertex_supports = [set().union(*edges) for edges in witnesses]
    degrees = []
    for target, support in enumerate(vertex_supports):
        neighbors = {v for v in range(modulus) if v != target and support & vertex_supports[v]}
        formula = {(x + v) % modulus for x in support for v in pair} - {target}
        assert formula == neighbors
        degrees.append(len(neighbors))

    q = 0.25
    holes = [0.0] * modulus
    for mask in range(1 << len(base)):
        retained = {x for i, x in enumerate(base) if (mask >> i) & 1}
        mass = q ** len(retained) * (1 - q) ** (len(base) - len(retained))
        sums = {sum(t) % modulus for t in product(retained, repeat=3)}
        for v in range(modulus):
            if v not in sums:
                holes[v] += mass
    for v, edges in enumerate(witnesses):
        assert holes[v] + 1e-12 >= prod(1 - q ** len(e) for e in edges)
    print(f"thinning: {modulus} exact neighborhoods, all {1 << len(base)} subsets, "
          f"degree range {min(degrees)}..{max(degrees)}")


if __name__ == "__main__":
    check_tree_and_carries()
    check_conditional_moment()
    check_offsets()
    check_planted_block()
    check_thinning_graph()
