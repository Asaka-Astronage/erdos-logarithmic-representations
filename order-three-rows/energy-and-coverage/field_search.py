"""Coordinate exchange in F_p^3, minimizing exact distinct-triple histogram costs."""
import json
from pathlib import Path

import numpy as np
from scipy import fft

HERE = Path(__file__).resolve().parent
PRIMES = (17, 23, 31, 41, 53, 61, 71)


def counts(points, p):
    f = np.zeros((p,) * 3, dtype=int)
    f[tuple(points.T)] = 1
    assert f.sum() == len(points)
    double = np.zeros_like(f)
    double[tuple((2 * points % p).T)] = 1
    triple = np.zeros_like(f)
    triple[tuple((3 * points % p).T)] = 1
    F = fft.rfftn(f)
    pair = np.rint(fft.irfftn(F**2, s=f.shape)).astype(int)
    ordered = np.rint(fft.irfftn(F**3, s=f.shape)).astype(int)
    repeated = np.rint(fft.irfftn(F * fft.rfftn(double), s=f.shape)).astype(int)
    return f, (pair - double) // 2, (ordered - 3 * repeated + 2 * triple) // 6, ordered


def shift(arr, x):
    return np.roll(arr, tuple(x), axis=(0, 1, 2))


def penalty(n, mode):
    if mode == 'energy':
        return n**2
    return np.minimum((n - 2)**2, (n - 6)**2) + 12 * (n == 0)


def stats(points, p):
    _, _, u, ordered = counts(points, p)
    return dict(holes=int((ordered == 0).sum()), peak=int(ordered.max()),
                energy=int(np.sum(ordered**2)), variance=float(ordered.var()),
                two_hits=int(((u == 2) | (u == 6)).sum()),
                actual_two_hits=int(((ordered == 12) | (ordered == 36)).sum()))


def search(start, order, p, mode):
    pts = start.copy()
    f, pairs, u, _ = counts(pts, p)
    moves = 0
    for i in order:
        a = pts[i].copy()
        f[tuple(a)] = 0
        pairs -= shift(f, a)
        u -= shift(pairs, a)
        base = penalty(u, mode)
        transformed = np.zeros((p, p, p//2+1), dtype=complex)
        for t in range(1, int(pairs.max()) + 1):
            mask = pairs == t
            if mask.any():
                transformed += fft.rfftn(penalty(u+t, mode)-base) * fft.rfftn(mask).conj()
        score = np.rint(fft.irfftn(transformed, s=f.shape)).astype(int)
        score[f != 0] = np.iinfo(int).max
        b = np.array(np.unravel_index(score.argmin(), f.shape))
        if score[tuple(b)] == score[tuple(a)]:
            b = a
        u += shift(pairs, b)
        assert int(penalty(u, mode).sum()-base.sum()) == score[tuple(b)]
        pairs += shift(f, b)
        f[tuple(b)] = 1
        pts[i] = b
        moves += int(np.any(a != b))
    assert np.array_equal(u, counts(pts, p)[2])
    return dict(points=pts.tolist(), moves=moves, **stats(pts, p))


def main():
    with (HERE/'field_witnesses.jsonl').open('w') as out:
        for p in PRIMES:
            rng = np.random.default_rng(20311+p)
            k = 3*p
            start = np.column_stack(np.unravel_index(rng.choice(p**3, k, replace=False), (p,)*3))
            order = np.concatenate([rng.permutation(k) for _ in range(2)])
            # Same number of updates per method; cap the large-prime transform budget.
            order = order[:min(2*k, 100 if p >= 53 else 2*k)]
            row = dict(p=p, updates=len(order), start=stats(start,p))
            for mode in ('energy','two'):
                row[mode] = search(start, order, p, mode)
            out.write(json.dumps(row)+'\n')
            out.flush()
            print(p, {k: (row[k]['holes'], round(row[k]['variance'],4), row[k]['two_hits'])
                      for k in ('start','energy','two')}, flush=True)


if __name__ == '__main__':
    main()
