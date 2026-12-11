"""Exact set metrics and colored diagnostics. Run with a single numerical thread."""
import csv
from itertools import combinations_with_replacement, product
from pathlib import Path

import numpy as np

PRIMES = (17, 23, 31, 37, 41, 47, 59, 71)
COEFF = ((1, 4, 25, 0), (-6, 9, 0, 1), (15, 36, -9, 3))


def unique(parts, p):
    return np.unique(np.concatenate(parts) % p, axis=0)


def array(*coords):
    return np.column_stack(coords).astype(np.int64)


def curve_k(p):
    t = np.arange(p)
    return [array(t, a*t**2, c*t**3+d*t**2+e*t) % p for a,c,d,e in COEFF]


def sum_counts(parts, p):
    """Integer bincount for three specified colors, including coincident colors."""
    a, b, c = parts
    pairs = (b[:, None] + c).reshape(-1, 3) % p
    return count_pairs(a, pairs, p)


def count_pairs(a, pairs, p):
    counts = np.zeros(p**3, dtype=np.int64)
    for batch in np.array_split(a, max(1, (len(a)*len(pairs)+99999)//100000)):
        # Component-wise addition followed by at most one subtraction.
        x, y, z = [(batch[:, i, None]+pairs[:, i]) for i in range(3)]
        indices = ((x-p*(x>=p))*p+y-p*(y>=p))*p+z-p*(z>=p)
        counts += np.bincount(indices.ravel(), minlength=p**3)
    assert counts.sum() == len(a)*len(pairs)
    return counts


def set_counts(a, p):
    # Enumerate distinct pair sums with their exact ordered multiplicities.
    pairs, mult = np.unique((a[:, None]+a).reshape(-1,3) % p,
                            axis=0, return_counts=True)
    out = np.zeros(p**3, dtype=np.int64)
    for m in np.unique(mult):
        out += int(m)*count_pairs(a, pairs[mult==m], p)
    assert out.sum() == len(a)**3
    return out


def plane_max(a, p):
    normals = [(1,b,c) for b,c in product(range(p), repeat=2)]
    normals += [(0,1,c) for c in range(p)]+[(0,0,1)]
    best = 0
    for i in range(0,len(normals),128):
        n = np.array(normals[i:i+128])
        d = (n @ a.T) % p + p*np.arange(len(n))[:,None]
        best = max(best, int(np.bincount(d.ravel()).max()))
    return best


def zeros(tangents, p):
    a,b,c = tangents
    cross = np.cross(a[:,None], b).reshape(-1,3) % p
    return int(np.count_nonzero(cross @ c.T % p == 0))


def metrics(name,p,parts):
    a = unique(parts,p)
    counts = set_counts(a,p)
    miss = np.count_nonzero(counts==0)
    return dict(name=name,p=p,n=len(a),n_over_p=f'{len(a)/p:.8f}',
                max_R=int(counts.max()),plane=plane_max(a,p),miss=miss,
                miss_frac=f'{miss/p**3:.10f}'), counts


def write_csv(filename, rows):
    with Path(filename).open('w') as f:
        w = csv.DictWriter(f, fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
