#!/usr/bin/env python3
"""Exact checks of the two-window question. Standard library only, no file writes."""
import argparse
import itertools
import math
import random
from collections import Counter
from fractions import Fraction


def score(histograms):
    """Convert the two histograms of unordered, strictly off-diagonal counts to D."""
    total = Fraction(0)
    for hist in histograms[:2]:
        width = sum(hist.values())
        mean = Fraction(sum(u * count for u, count in hist.items()), width)
        exceptions = width - hist[1] - hist[4]
        total += (2 * mean - 4) ** 2 + Fraction(8 * exceptions, width)
    return total / 2


def direct(points, n):
    """Enumerate every unordered pair, including pairs with sum below n/4."""
    counts = [0] * (2 * n)
    for a, b in itertools.combinations(points, 2):
        counts[a + b] += 1
    cuts = (n // 4, n // 2, n, 2 * n)
    return [Counter(counts[a:b]) for a, b in zip(cuts, cuts[1:])], max(counts[:cuts[0]])


def small_census(n):
    """All 2**n sets, with and without the short-difference condition."""
    best = [None, None]
    feasible = [0, 0]
    for mask in range(1 << n):
        points = [i for i in range(n) if mask >> i & 1]
        hist, _ = direct(points, n)
        if any(max(h) > 4 for h in hist):
            continue
        separated = all(b - a > 2 for a, b in zip(points, points[1:]))
        value = score(hist)
        for index in range(1 + int(separated)):
            feasible[index] += 1
            if best[index] is None or value < best[index]:
                best[index] = value
    if n == 16:
        assert best == [3, 13]
    print(f'N={n:2} subsets={1 << n} feasible={feasible} minima={list(map(str, best))}')


def next_prime(m):
    candidate = m + 1
    while any(candidate % d == 0 for d in range(2, math.isqrt(candidate) + 1)):
        candidate += 1
    return candidate


def offsets(h):
    q = 3 * ((h + 3) // 3)
    base = 48 * q
    p = next_prime(base)
    indexed = []
    for block in range(2, 8):
        for residue in range(q):
            copies = 4 if residue < q // 3 else 1
            for k in range(copies):
                i = (4 * (block - 2) + k) * q + residue
                indexed.append((block, base * (i * i % p) + i))
    assert len(indexed) == 12 * q
    tags = sorted(v for _, v in indexed)
    assert min(b - a for a, b in zip(tags, tags[1:])) > h
    all_sums = [a + b for a, b in itertools.combinations_with_replacement(tags, 2)]
    assert len(set(all_sums)) == len(all_sums)
    guard = base * p
    assert tags[-1] < guard < 4608 * q * q
    return q, p, guard, indexed


def compressed(low, high, n):
    """Exact histogram over [n/4,2n), using AP range additions in each residue.
    Treat a high-high pair as a singleton event, even when it hits another event.
    The low-low support must end below n/4. No ideal-label or guard formula used.
    """
    q = low.step
    assert len(low) >= 2 and low[-1] + low[-2] < n // 4
    assert n % 4 == 0
    changes = [Counter() for _ in range(q)]

    def add_interval(first, length):
        k, r = divmod(first, q)
        changes[r][k] += 1
        changes[r][k + length] -= 1

    for y in high:
        add_interval(low[0] + y, len(low))
    for y, z in itertools.combinations(high, 2):
        add_interval(y + z, 1)

    hist = [Counter() for _ in range(3)]
    for residue, events in enumerate(changes):
        cuts = [(x - residue + q - 1) // q for x in (n // 4, n // 2, n, 2 * n)]
        assert all(0 <= k <= cuts[-1] for k in events)
        boundaries = sorted(set(events).union(cuts))
        value = 0
        for a, b in zip(boundaries, boundaries[1:]):
            value += events[a]
            if a < cuts[0]:
                continue
            window = 0 if a < cuts[1] else 1 if a < cuts[2] else 2
            hist[window][value] += b - a
        assert value + events[boundaries[-1]] == 0
    assert [sum(h.values()) for h in hist] == [n // 4, n // 2, n]
    return hist


def construction(h, ratio, pair_check=False, compact=False):
    if compact:
        assert h == 2
        q, guard, label = 3, 42, 'compact'
        rows = [(5, 12, 15, 18, 22, 30), (0, 6, 10, 21, 27, 41),
                (0, 3, 12, 15, 19, 35), (3, 9, 15, 19, 33, 41),
                (6, 9, 18, 23, 30, 37), (0, 9, 22, 27, 36, 41)]
        indexed = [(j, v) for j, row in enumerate(rows, 2) for v in row]
        for row in rows:
            assert Counter(v % q for v in row) == {0: 4, 1: 1, 2: 1}
        pairs = Counter((j + k, v + u) for (j, v), (k, u) in itertools.combinations(indexed, 2))
        assert max(pairs.values()) <= 4 and all(s < 2 * guard for _, s in pairs)
    else:
        q, p, guard, indexed = offsets(h)
        label = f'p={p}'
    w = guard * ratio
    n = 8 * w
    low = range(2 * guard, w - guard, q)
    high = sorted(block * w + v for block, v in indexed)
    assert low[-1] < high[0] and high[-1] < n
    min_gap = min(q, high[0] - low[-1], min(b - a for a, b in zip(high, high[1:])))
    assert min_gap > h
    # Squared, integer forms of |P| <= 25 sqrt(RN) and min_gap >= sqrt(N)/(192 sqrt(R)).
    assert (len(low) + len(high)) ** 2 <= 625 * ratio * n
    assert min_gap ** 2 * 192 ** 2 * ratio >= n
    hist = compressed(low, high, n)
    peaks = [max(item) for item in hist]
    assert max(peaks) <= 4
    value = score(hist)
    error = Fraction(4 * guard, w)
    assert value <= 64 * error ** 2 + 8 * error
    moved_center = low[0] + low[-1] + 2 * w
    moved_pairs = len(low) // 2
    assert n // 4 <= moved_center < n // 2
    assert high[0] - (low[-1] + w) > h
    if pair_check:
        literal, low_peak = direct(list(low) + high, n)
        assert literal == hist and low_peak == moved_pairs
        shifted = set(range(low.start + w, low.stop + w, q)).union(high)
        actual = sum(x < moved_center - x and moved_center - x in shifted for x in shifted)
        assert actual >= moved_pairs
    exceptions = [sum(row[u] for u in (0, 2, 3)) for row in hist[:2]]
    print(f'H={h} q={q} {label} C={guard} W/C={ratio} N={n} size={len(low)+len(high)} '
          f'minGap={min_gap} peaks={peaks} bad={exceptions} D={float(value):.10g} '
          f'exact={value} shiftedPeakAtLeast={moved_pairs} direct={pair_check}')
    if pair_check:
        print('  U=0,1,2,3,4:', [[row[u] for u in range(5)] for row in hist])
    if (compact and ratio == 4) or (not compact and ratio == 65536):
        # All offsets of 4L from the preceding multiple of 8q.
        scores = []
        for pad in range(0, 8 * q, 4):
            padded_n = n + pad
            padded = compressed(low, high, padded_n)
            if compact:
                assert padded == direct(list(low) + high, padded_n)[0]
            assert max(max(row) for row in padded) <= 4
            value = score(padded)
            relative_guard = Fraction(guard, padded_n)
            assert value <= (1040 * relative_guard) ** 2 + 1024 * relative_guard
            scores.append(value)
        print(f'  padded endpoints: {len(scores)} cases, largest D={float(max(scores)):.10g}')


def mask_add(levels, hits):
    """levels[i] has a bit at n exactly when U(n) >= i+1."""
    if levels[3] & hits:
        return None
    return (levels[0] | hits, levels[1] | (levels[0] & hits),
            levels[2] | (levels[1] & hits), levels[3] | (levels[2] & hits))


def mask_remove(levels, hits):
    a, b, c, d = levels
    return a & (~hits | b), b & (~hits | c), c & (~hits | d), d & ~hits


def anneal(n, h, seed, steps):
    """Feasible-only insert/delete/swap search. Its best D is an upper bound."""
    rng = random.Random(seed)
    lsize = n // 4
    lower_mask = ~((1 << lsize) - 1)
    window_masks = ((1 << (2 * lsize)) - (1 << lsize), (1 << n) - (1 << (2 * lsize)))
    widths = (lsize, 2 * lsize)

    def numerator(levels):
        sums, bad = [], []
        for mask, width in zip(window_masks, widths):
            a, b, c, d = [(level & mask).bit_count() for level in levels]
            sums.append(a + b + c + d)
            bad.append(width - (a - b) - d)
        return ((2 * sums[0] - 4 * lsize) ** 2 + (sums[1] - 4 * lsize) ** 2
                + 8 * lsize * bad[0] + 4 * lsize * bad[1])

    points, bits, levels = [], 0, (0, 0, 0, 0)
    current = best = numerator(levels)
    witness = []
    for t in range(steps):
        move = rng.random() if points else 0.99
        proposal, updated = bits, levels
        remove = rng.choice(points) if move < 0.80 else None
        add = rng.randrange(n) if move >= 0.15 else None
        if remove is not None:
            proposal ^= 1 << remove
            updated = mask_remove(updated, (proposal << remove) & lower_mask)
        if add is not None:
            left, right = max(0, add - h), min(n, add + h + 1)
            if proposal & ((1 << right) - (1 << left)):
                continue
            updated = mask_add(updated, (proposal << add) & lower_mask)
            if updated is None:
                continue
            proposal |= 1 << add
        trial = numerator(updated)
        temp = 0.55 * math.sqrt(64 / n) * 0.02 ** (t / (steps - 1))
        delta = (trial - current) / (2 * lsize ** 2)
        if delta > 0 and rng.random() >= math.exp(-delta / temp):
            continue
        bits, levels, current = proposal, updated, trial
        if remove is not None:
            points.remove(remove)
        if add is not None:
            points.append(add)
        if current < best:
            best, witness = current, sorted(points)
    hist, _ = direct(witness, n)
    assert max(max(row) for row in hist) <= 4
    assert all(b - a > h for a, b in zip(witness, witness[1:]))
    value = Fraction(best, 2 * lsize ** 2)
    assert value == score(hist)
    return value, witness


def searches():
    for n in (64, 128, 256, 512):
        for h in (0, 2):
            trials = [anneal(n, h, seed, 18000) for seed in range(6)]
            value, witness = min(trials)
            values = sorted(float(v) for v, _ in trials)
            median = (values[2] + values[3]) / 2
            print(f'N={n} H={h} best={float(value):.8f} median={median:.8f} '
                  f'exact={value} points={witness}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', nargs='?', default='all',
                        choices=['all', 'small', 'family', 'search'])
    args = parser.parse_args()
    if args.mode in ('all', 'small'):
        for n in (4, 8, 12, 16):
            small_census(n)
    if args.mode in ('all', 'family'):
        for ratio in (4, 16, 64, 256, 1024):
            construction(2, ratio, pair_check=(ratio <= 256), compact=True)
        for h in (2, 5, 11):
            for ratio in (4, 16, 256, 4096, 65536, 1048576):
                construction(h, ratio, pair_check=(h == 2 and ratio == 4))
    if args.mode in ('all', 'search'):
        searches()


if __name__ == '__main__':
    main()
