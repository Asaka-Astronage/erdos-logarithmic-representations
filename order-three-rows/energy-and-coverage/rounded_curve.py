"""Affine cubic curve over q, then nearest-mesh rounding to F_p^3."""
import json
from math import isqrt
from pathlib import Path
import numpy as np
from field_search import stats

HERE = Path(__file__).resolve().parent


def next_prime(n):
    while any(n % j == 0 for j in range(2, isqrt(n) + 1)):
        n += 1
    return n


def frame(rng, q):
    while True:
        mat = rng.integers(q, size=(3, 3))
        if int(mat[0] @ np.cross(mat[1], mat[2])) % q:
            return mat


def main():
    with (HERE/'rounded_witnesses.jsonl').open('w') as out:
        for p in (17, 23, 31, 41, 53, 61, 71, 101):
            q = next_prime(3*p)
            t = np.arange(q, dtype=np.int64)
            curve = np.column_stack((t, t*t % q, t*t*t % q))
            rng = np.random.default_rng(300001+p)
            records = []
            best = None
            rejected = 0
            while len(records) < 40:
                mat = frame(rng,q)
                u = rng.integers(q,size=3)
                src = (curve @ mat.T + u) % q
                pts = ((2*p*src + q)//(2*q)) % p
                if len(np.unique(pts,axis=0)) < q:
                    rejected += 1
                    continue
                pts = pts[:3*p]
                info = stats(pts,p)
                records.append([info['holes'],info['variance'],info['peak']])
                if best is None or info['variance'] < best['variance']:
                    best = dict(**info, points=pts.tolist(), matrix=mat.tolist(),
                                translation=u.tolist())
            out.write(json.dumps(dict(p=p,q=q,best=best,records=records,rejected=rejected))+'\n')
            out.flush()
            print(p,q,rejected,np.mean(records,axis=0),best['variance'],best['holes'],flush=True)


if __name__ == '__main__':
    main()
