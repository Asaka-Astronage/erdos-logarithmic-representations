"""Finite searches and integer verification. All tuples are ordered."""
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent


class Space:
    def __init__(self, p):
        self.p = p
        self.points = np.indices((p, p, p)).reshape(3, -1).T
        self.n = p**3
        self.dirs = np.array([v for v in self.points if next((a for a in v if a), 0) == 1])
        self.proj = self.dirs @ self.points.T % p
        self.offset = p * np.arange(len(self.dirs))[:, None]
        self.weights = np.array([p*p, p, 1])

    def counts(self, ids):
        bins = self.offset + self.proj[:, ids]
        return np.bincount(bins.ravel(), minlength=self.p * len(self.dirs)).reshape(-1, self.p)

    def sums(self, *sets):
        sums = np.zeros((1, 3), dtype=int)
        for ids in sets:
            sums = ((sums[:, None] + self.points[ids]) % self.p).reshape(-1, 3)
        return np.bincount(sums @ self.weights, minlength=self.n)

    def summary(self, ids):
        r = self.sums(ids, ids, ids)
        return dict(k=len(ids), holes=int(sum(r == 0)), P=int(self.counts(ids).max()),
                    S=int(self.sums(ids, ids).max()), T=int(r.max()),
                    log_mgf_1=float(logsumexp(r) - np.log(self.n)),
                    hist=np.bincount(r).tolist())

    def characterize(self, factors):
        nums = [self.counts(row) for row in factors]
        zeros = [np.ptp(arr, axis=1) == 0 for arr in nums]
        covered = np.logical_or.reduce(zeros)
        cross = self.sums(*factors)
        assert np.all(covered) == (cross.min() == cross.max())
        for row, arr in zip(factors, nums):
            k = len(row)
            assert self.p * ((arr - k//self.p)**2).sum() == self.n*k-k*k
        return dict(Pf=[int(n.max()) for n in nums], Z=[int(z.sum()) for z in zeros],
                    missing_dirs=int(sum(~covered)), cross=[int(cross.min()), int(cross.max())],
                    union=self.summary(np.unique(np.concatenate(factors))))


def skew(s, m):
    # Layers z=0,1 (and optionally 2). Cyclic permutations give the other factors.
    pts = np.array([(t, (j % 2)*t % s.p, j) for j in range(m) for t in range(s.p)])
    return [np.sort(np.roll(pts, i, axis=1) @ s.weights) for i in range(3)]


def exact_walk(s, m, rng, attempts=2800):
    factors = skew(s, m)
    metrics = s.characterize(factors)
    start = metrics
    def score(x):
        u = x["union"]
        return max(x["Pf"]), sum(x["Pf"]), u["P"], u["T"], u["S"]
    best = (score(metrics), [r.copy() for r in factors], metrics)
    # Move one point while maintaining all required balanced directions exactly.
    # A point replacement preserves a projection histogram iff its displacement
    # lies in the kernel of that normal. A two-point switch can swap its bins.
    accepted = 0
    for it in range(attempts):
        j = it % 3
        left, right = [s.counts(factors[i]) for i in range(3) if i != j]
        required = (np.ptp(left, axis=1) != 0) & (np.ptp(right, axis=1) != 0)
        row = factors[j]
        old = rng.choice(row, size=2, replace=False)
        x = int(rng.integers(s.n))
        y = int(((s.points[old].sum(axis=0)-s.points[x]) % s.p) @ s.weights)
        if x == y or x in row or y in row:
            continue
        # The two sums of projections agree. Membership of x in the old two
        # bins is therefore necessary and sufficient on each required normal.
        bins = s.proj[required]
        if np.any((bins[:, x] != bins[:, old[0]]) & (bins[:, x] != bins[:, old[1]])):
            continue
        proposed = factors.copy()
        proposed[j] = np.sort(np.r_[np.setdiff1d(row, old), x, y])
        res = s.characterize(proposed)
        assert res["cross"] == [m**3]*2
        accepted += 1
        if score(res) < best[0]:
            best = score(res), [r.copy() for r in proposed], res
        if score(res) <= score(metrics) or rng.random() < .12:
            factors, metrics = proposed, res
    return dict(start=start, accepted=accepted, attempts=attempts, best=best[2],
                factors=[r.tolist() for r in best[1]])


def unrestricted(s, m, rng, iterations=2400):
    k = m*s.p
    # Update the ordered convolution cube under one point exchange by the
    # binomial formula. All arrays and group translations are integer valued.
    shape = (s.p,)*3
    def shift(f, v):
        return np.roll(f, v, axis=(0, 1, 2))
    def atom(f, v, inc):
        f[tuple(v % s.p)] += inc
    def cost(r):
        return int((r == 0).sum())*120 + int(r.max())
    best = None
    for restart in range(3):
        ids = rng.choice(s.n, k, replace=False)
        f = np.zeros(shape, dtype=np.int64)
        f.flat[ids] = 1
        pair = s.sums(ids, ids).reshape(shape)
        triple = s.sums(ids, ids, ids).reshape(shape)
        for i in range(iterations + 1):
            e = cost(triple)
            if best is None or e < best[0]:
                best = e, np.flatnonzero(f)
            if i == iterations:
                break
            a = s.points[rng.choice(np.flatnonzero(f))]
            b = s.points[rng.choice(np.flatnonzero(1-f))]
            # g=f-delta_a, R2(g), R3(g), then g+delta_b.
            g = f.copy()
            atom(g, a, -1)
            r2 = pair-2*shift(f, a)
            atom(r2, 2*a, 1)
            r3 = triple-3*shift(r2, a)-3*shift(g, 2*a)
            atom(r3, 3*a, -1)
            r3 += 3*shift(r2, b)+3*shift(g, 2*b)
            atom(r3, 3*b, 1)
            temp = 1 + 65*(1-i/iterations)**2
            delta = cost(r3)-e
            if delta <= 0 or rng.random() < np.exp(-delta/temp):
                pair = r2+2*shift(g, b)
                atom(pair, 2*b, 1)
                atom(g, b, 1)
                f, triple = g, r3
        final = np.flatnonzero(f)
        assert np.array_equal(triple.ravel(), s.sums(final, final, final))
        assert np.array_equal(pair.ravel(), s.sums(final, final))
    row = best[1]
    return dict(points=row.tolist(), **s.summary(row))


def main():
    results = []
    for p, m in itertools.product((3, 5, 7, 11, 13), (2, 3)):
        s = Space(p)
        exact = exact_walk(s, m, np.random.default_rng(60000+p*10+m))
        free = unrestricted(s, m, np.random.default_rng(70000+p*10+m))
        results.append(dict(p=p, m=m, exact=exact, free=free))
        print(p, m, exact["accepted"], exact["best"]["Pf"], exact["best"]["union"]["P"],
              exact["best"]["union"]["S"], exact["best"]["union"]["T"],
              free["holes"], free["P"], free["S"], free["T"], flush=True)
    (HERE / "rows.json").write_text(json.dumps(results, indent=1)+"\n")


if __name__ == "__main__":
    main()
