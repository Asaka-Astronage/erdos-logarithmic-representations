"""Check archived finite witnesses by direct ordered convolution and test interval shifts."""
import argparse
import json
import math
import os
from pathlib import Path


RESULTS = Path(__file__).resolve().parent / 'results'


def read_rows(name):
    return [json.loads(line) for line in (RESULTS / name).read_text().splitlines()]


def count(points, x):
    last_sum = 2 * max(points, default=0)
    counts = [0] * (1 + max(x, last_sum))
    for a in points:
        for b in points:
            counts[a + b] += 1
    # Prefix counts for every possible window start in every dyadic shell.
    prefix = [0]
    for a in range(x + 1):
        prefix.append(prefix[-1] + (a in points))
    local = 0
    for a in range(1, x + 1):
        scale = 1 << (a.bit_length() - 1)
        width = math.isqrt(scale - 1) + 1
        right = min(x + 1, 2 * scale, a + width)
        local = max(local, prefix[right] - prefix[a])
    return counts, local


def verify_archive():
    rows = []
    for name in ('exact.jsonl', 'exact_odd.jsonl', 'sat_128_w1.jsonl',
                 'sat_128_w2.jsonl', 'sat_160_w1.jsonl',
                 'local.jsonl', 'local_window.jsonl', 'deep_2048_w2.jsonl'):
        archive = read_rows(name)
        for row in archive:
            x = row['x']
            points = set(row['points'])
            assert len(points) == row['size'] and points <= set(range(x + 1))
            counts, local = count(points, x)
            assert max(counts) == row['peak'] <= row['k']
            assert counts[1:x + 1].count(0) == row['holes']
            assert local == row['local'] and (not row.get('window', 0) or local <= row['window'])
        rows.append((name, len(archive)))
    return dict(test='independent ordered convolution and window counts', files=rows)


def exhaustive_sidon(x, k):
    """Enumerate every valid increasing set for the two Sidon conventions."""
    target = (1 << (x+1)) - 2
    minimum, visited = x, 0

    def extend(first, points, controlled, covered):
        nonlocal minimum, visited
        visited += 1
        minimum = min(minimum, (target & ~covered).bit_count())
        for a in range(first, x+1):
            paired = points << a
            diagonal = 1 << (2*a)
            new = paired if k == 3 else paired | diagonal
            if not (controlled & new):
                extend(a+1, points | (1 << a), controlled | new, covered | paired | diagonal)

    extend(0, 0, 0, 0)
    return dict(test='exhaustive valid subsets', x=x, k=k, minimum=minimum, visited=visited)


def repair(row):
    x = row['x']
    original = set(row['points'])
    old, _ = count(original, x)
    result = set(original)
    shifts = []
    for start, stop in ((16, 64), (64, 512), (512, x + 1)):
        misses = {n for n in range(start, stop) if not old[n]}
        available = range(1, start // 8 + 1)
        used = []
        while misses:
            h = max(available, key=lambda h: sum(bool(old[n - h]) for n in misses))
            saved = {n for n in misses if old[n - h]}
            if not saved:
                break
            result.update(h + a for a in original if 3 * a >= start and a <= stop)
            used.append(h)
            misses -= saved
        shifts.append(dict(start=start, stop=stop, shifts=used, unsaved=sorted(misses)))
    counts, local = count(result, max(result | {x}))
    missing = [n for n in range(1, x + 1) if not counts[n]]
    return dict(test='finite interval shifts', x=x, seed=row['seed'], k=row['k'],
                window=row['window'], before=row['holes'], original_size=len(original),
                after=len(missing), remaining=missing, peak=max(counts), local=local,
                size=len(result), stages=shifts)


if __name__ == '__main__':
    if os.getloadavg()[0] > 18:
        raise SystemExit('One-minute load exceeds 18. No verification started.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lower-bounds', action='store_true',
                        help='recheck positive SAT lower bounds with CaDiCaL')
    parser.add_argument('--sidon', action='store_true',
                        help='verify K=2 and K=3 minima by exhaustive enumeration')
    args = parser.parse_args()
    if args.sidon:
        for name in ('exact.jsonl', 'exact_odd.jsonl'):
            for row in read_rows(name):
                if row['k'] in (2, 3) and row['window'] == 0:
                    if os.getloadavg()[0] > 18:
                        raise SystemExit('One-minute load exceeds 18. No enumeration started.')
                    checked = exhaustive_sidon(row['x'], row['k'])
                    assert checked['minimum'] == row['lower'] == row['upper']
                    print(json.dumps(checked), flush=True)
        raise SystemExit(0)
    if args.lower_bounds:
        from finite_search import solve
        for name in ('exact.jsonl', 'exact_odd.jsonl', 'sat_128_w1.jsonl', 'sat_160_w1.jsonl'):
            for row in read_rows(name):
                lower = row['lower']
                if lower:
                    status, _ = solve(row['x'], row['k'], lower - 1, 120, row['window'], 'cadical')
                    print(json.dumps(dict(solver='cadical', x=row['x'], k=row['k'],
                                          window=row['window'], budget=lower-1, status=status)), flush=True)
                    assert status == 'UNSAT'
        raise SystemExit(0)
    print(json.dumps(verify_archive()))
    cases = [r for r in read_rows('local_window.jsonl') if r['x'] == 2048 and r['window'] == 2]
    for k in (6, 8, 12):
        best = min((r for r in cases if r['k'] == k), key=lambda r: r['holes'])
        print(json.dumps(repair(best)))
    print(json.dumps(repair(read_rows('deep_2048_w2.jsonl')[0])))
