"""Matched-start one-point exchanges. Run with one numerical thread."""
from pathlib import Path
import json
import math
import numpy as np
from scipy import fft

HERE = Path(__file__).resolve().parent
AXES = (0, 1, 2)

def shifted(a, v):
    return np.roll(a, tuple(v), axis=AXES)

def direct(points, p):
    f = np.zeros((p,)*3, dtype=np.int32)
    f[tuple(points.T)] = 1
    assert int(f.sum()) == len(points)
    pairs = sum(shifted(f, a) for a in points)
    triples = sum(shifted(pairs, a) for a in points)
    return f, pairs, triples

def increment(f, pairs, a):
    p = f.shape[0]
    d = 3*(shifted(pairs, a) + shifted(f, 2*a))
    d[tuple(3*a % p)] += 1
    return d

def energy(t):
    return int(np.square(t, dtype=np.int64).sum())

def stats(t):
    mu = t.mean()
    holes = int(np.count_nonzero(t == 0))
    return dict(holes=holes, energy=energy(t), peak=int(t.max()),
                h_ratio=holes/t.size*math.exp(mu/6), v_ratio=t.var()/mu)

def search(start, p, orders, method):
    pts = start.copy()
    k = len(pts)
    f, pairs, r = direct(pts, p)
    ix = np.arange(p)
    twice, thrice = (np.ix_(*([m*ix % p]*3)) for m in (2, 3))
    accepted = []
    for order in orders:
        moves = 0
        for idx in order:
            a = pts[idx].copy()
            f[tuple(a)] = 0
            pairs -= 2*shifted(f, a)
            pairs[tuple(2*a % p)] -= 1
            r -= increment(f, pairs, a)
            if method == 'energy':
                g = fft.rfftn(f)
                power = g.real**2 + g.imag**2
                linear = fft.irfftn(g*power*(6*power+18), s=f.shape)
                quadratic = fft.irfftn(6*g**2*power, s=f.shape)
                cost = np.rint(linear + quadratic[twice]).astype(np.int64)
                cost += 2*r[thrice] + 6*pairs[twice] + 6*f
                cost[f != 0] = np.iinfo(np.int64).max
                b = np.array(np.unravel_index(cost.argmin(), f.shape))
                if cost[tuple(a)] == cost[tuple(b)]:
                    b = a
                predicted = int(cost[tuple(b)]) + energy(r) + 9*(energy(pairs)+k-1)+1
            else:
                holes = (r == 0)
                freq = fft.rfftn(holes)*fft.rfftn(pairs > 0).conj()
                gains = np.rint(fft.irfftn(freq, s=f.shape)).astype(np.int32)
                gains[f != 0] = -1
                # Keep all strictly better primary scores and fill a tied cutoff by ID.
                flat = gains.ravel()
                cutoff = np.partition(flat, -8)[-8]
                good = np.flatnonzero(flat > cutoff)
                short = np.r_[good, np.flatnonzero(flat == cutoff)[:8-len(good)]]
                b = a
                old = r + increment(f, pairs, a)
                best = (np.count_nonzero(old == 0), energy(old))
                for loc in short:
                    x = np.array(np.unravel_index(loc, f.shape))
                    trial = r + increment(f, pairs, x)
                    score = (np.count_nonzero(trial == 0), energy(trial))
                    if score < best:
                        best, b = score, x
            r += increment(f, pairs, b)
            if method == 'energy':
                assert energy(r) == predicted
            pairs += 2*shifted(f, b)
            pairs[tuple(2*b % p)] += 1
            f[tuple(b)] = 1
            pts[idx] = b
            moves += int(np.any(a != b))
        accepted.append(moves)
    for got, ref in zip((f,pairs,r), direct(pts,p)):
        assert np.array_equal(got, ref)
    return dict(**stats(r), pair_peak=int(pairs.max()), accepted=accepted, points=pts.tolist())

def main():
    with (HERE/'scaling.jsonl').open('w') as out:
        for p in (7,11,13,17,19,23,29,31):
            for c in (2.5,3,4):
                k = int(c*p + .5)
                for seed in range(3):
                    rng = np.random.default_rng(7700000 + 10000*p + 10*k + seed)
                    start = np.column_stack(np.unravel_index(rng.choice(p**3, k, replace=False),(p,)*3))
                    orders = [rng.permutation(k) for _ in range(2)]
                    row = dict(p=p,c=c,k=k,seed=seed,start=stats(direct(start,p)[2]))
                    for method in ('energy','holes'):
                        row[method] = search(start,p,orders,method)
                    out.write(json.dumps(row)+'\n')
                    out.flush()
            print('verified p', p, flush=True)

if __name__ == '__main__':
    main()
