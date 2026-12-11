"""Fixed-size one-point exchanges, with exact verification of every saved row."""
import csv
import json
from math import comb, exp
from pathlib import Path
import numpy as np
from scipy import fft

ROOT = Path(__file__).resolve().parent
PRIMES = (11,17,23,31,41)
SIZES = (2,2.5,3)


def shifted(a, x):
    return np.roll(a, tuple(x), axis=(0,1,2))


def add_at_point(base, pairs, x):
    # Changes to the triple and pair arrays when x is adjoined.
    triple = 3*shifted(pairs,x) + 3*shifted(base,2*x)
    pair = 2*shifted(base,x)
    triple[tuple(3*x % base.shape[0])] += 1
    pair[tuple(2*x % base.shape[0])] += 1
    return triple, pair


def direct(points,p):
    a = np.zeros((p,)*3,dtype=np.int32)
    a[tuple(points.T)] = 1
    assert int(a.sum()) == len(points)
    sums = ((points[:,None,:]+points)%p).reshape(-1,3)
    pair = np.zeros_like(a)
    np.add.at(pair,tuple(sums.T),1)
    triple = sum(shifted(pair,x) for x in points)
    assert int(triple.sum()) == len(points)**3
    return a,pair,triple


def metrics(p,points,pair,triple,method):
    normals = [(1,i,j) for i in range(p) for j in range(p)]
    normals += [(0,1,j) for j in range(p)]+[(0,0,1)]
    plane = max(np.bincount((points@n)%p).max() for n in normals)
    k = len(points)
    return dict(p=p,k=k,method=method,holes=int((triple==0).sum()),
                fraction=float(np.mean(triple==0)),poisson=exp(-(k/p)**3/6),
                poisson_finite=exp(-comb(k+2,3)/p**3),
                T=int(triple.max()),S=int(pair.max()),P=int(plane))


def score(counts):
    return (int((counts==0).sum()), int(counts.max()),
            int(np.sum(counts*counts,dtype=np.int64)))


def exchange(p,k):
    rng = np.random.default_rng(70305 + 1000*p + k)
    points = np.column_stack(np.unravel_index(rng.choice(p**3,k,replace=False),(p,)*3))
    a,pair,triple = direct(points,p)
    rows = [metrics(p,points,pair,triple,'uniform')]
    best = score(triple)
    for _ in range(2):
        for idx in rng.permutation(k):
            old = points[idx].copy()
            a[tuple(old)] = 0
            pair -= 2*shifted(a,old)
            pair[tuple(2*old%p)] -= 1
            change,_ = add_at_point(a,pair,old)
            triple -= change
            # Number of holes in each translate of the *support* of the pair sum.
            spectral = fft.rfftn(triple==0) * fft.rfftn(pair>0).conj()
            gains = np.rint(fft.irfftn(spectral,s=a.shape)).astype(np.int32)
            gains[a!=0] = -1
            # Use deterministic tie order for the shortlist.
            options = np.argsort(-gains.ravel(),kind='stable')[:8]
            winner = old
            for j in options:
                x = np.array(np.unravel_index(j,a.shape))
                change,_ = add_at_point(a,pair,x)
                trial = score(triple+change)
                if trial < best:
                    best,winner = trial,x
            change,change_pair = add_at_point(a,pair,winner)
            triple += change
            pair += change_pair
            a[tuple(winner)] = 1
            points[idx] = winner
    assert score(triple)==best
    for v,w in zip((a,pair,triple),direct(points,p)):
        assert np.array_equal(v,w)
    rows.append(metrics(p,points,pair,triple,'exchange'))
    return rows,points


if __name__=='__main__':
    points_file = {}
    with (ROOT/'local_search.csv').open('w') as f:
        writer = None
        for p in PRIMES:
            for ratio in SIZES:
                k = int(ratio*p+0.5)
                rows,points = exchange(p,k)
                if writer is None:
                    writer = csv.DictWriter(f,fieldnames=rows[0])
                    writer.writeheader()
                writer.writerows(rows)
                f.flush()
                points_file[f'{p},{k}'] = points.tolist()
    (ROOT/'exchange_points.json').write_text(json.dumps(points_file)+'\n')
