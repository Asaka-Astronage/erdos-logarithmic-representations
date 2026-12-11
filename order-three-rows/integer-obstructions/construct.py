"""Exact ordered integer profiles for the greedy and arithmetic candidates."""
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.signal import fftconvolve

HERE = Path(__file__).resolve().parent
SCALES = [1000, 3000, 10000, 30000, 50000, 100000]


def fft_profile(points, n):
    mask = np.zeros(max(points) + 1)
    mask[points] = 1
    real = fftconvolve(fftconvolve(mask, mask), mask)
    rounded = np.rint(real)
    assert np.max(abs(real - rounded)) < 1e-5
    return np.pad(rounded.astype(int), (0, max(0, n + 1 - len(real))))[:n+1]


def stats(points, r, n):
    clip = r[:n+1]
    count = sum(a <= n for a in points)
    l = math.log(n)
    peak = int(clip.max())
    holes = np.where(clip == 0)[0]
    gap = int(np.diff(np.r_[-1, np.where(clip > 0)[0], n+1]).max()-1)
    return dict(n=n, size=int(count), peak=peak, shell_peak=int(clip[n//2:].max()),
                mean=float(clip.mean()), holes=len(holes), gap=gap, gap_times_peak=gap*peak,
                cube_bound=math.ceil(sum(a <= n//3 for a in points)**3/(n+1)),
                ratios=[peak/l, peak*math.log(l)/l, peak/math.sqrt(l), peak/math.log(l)])


def greedy(n, theta, budget):
    points = np.array([0], dtype=int)
    pairs = np.zeros(2*n+1, dtype=np.int32)
    triples = np.zeros(3*n+1, dtype=np.int32)
    pairs[0] = triples[0] = 1
    hole = 1
    checkpoints = []
    chosen = []
    while hole <= n:
        pair_support = np.flatnonzero(pairs[:2*points.max()+1])
        delta_one = 3*pairs[pair_support]
        # Every single-point repair, including two and three copies of the new point.
        candidates = np.unique(np.r_[hole-pair_support[pair_support <= hole],
                                      (hole-points[(points <= hole) & ((hole-points)%2 == 0)])//2,
                                      [hole//3] if hole%3 == 0 else []]).astype(int)
        candidates = np.setdiff1d(candidates, points, assume_unique=True)
        if budget and len(candidates) > budget:
            candidates = candidates[np.linspace(0, len(candidates)-1, budget, dtype=int)]
        exp_one = np.expm1(theta * delta_one)
        best, selected = float('inf'), None
        if budget:
            for x in candidates:
                # Add the three pieces successively so overlaps have the right exponent.
                twice = 2*x+points
                score = np.sum(np.exp(theta*triples[x+pair_support])*exp_one)
                score += np.expm1(3*theta)*np.exp(theta*(triples[twice]+3*pairs[x+points])).sum()
                score += np.expm1(theta)*np.exp(theta*(triples[3*x]+3*pairs[2*x]))
                if score < best:
                    best, selected = score, int(x)
        else:
            # Correlation gives the one-copy term for every x simultaneously.
            last = int(pair_support[-1])
            kernel = np.zeros(last+1)
            kernel[pair_support] = exp_one
            weights = np.expm1(theta*triples[:3*hole+1])
            corr = fftconvolve(weights, kernel[::-1])
            # The subtracted constant sum(kernel) is common to every candidate.
            scores = corr[last+candidates].copy()
            for offset in range(0,len(candidates),256):
                xs = candidates[offset:offset+256]
                m = xs[:,None]
                scores[offset:offset+len(xs)] += np.expm1(3*theta)*np.exp(
                    theta*(triples[2*m+points]+3*pairs[m+points])).sum(axis=1)
                scores[offset:offset+len(xs)] += np.expm1(theta)*np.exp(
                    theta*(triples[3*xs]+3*pairs[2*xs]))
            tol = 1.e-10*max(1,abs(scores.min()))
            selected = int(candidates[np.flatnonzero(scores<=scores.min()+tol)[0]])
        x = selected
        triples[x+pair_support] += delta_one
        triples[2*x+points] += 3
        triples[3*x] += 1
        pairs[x+points] += 2
        pairs[2*x] += 1
        points = np.sort(np.append(points, x))
        chosen.append([int(hole), x])
        assert triples[hole] > 0
        missing = np.flatnonzero(triples[hole:n+1] == 0)
        hole = int(hole + missing[0]) if missing.size else n+1
        while len(checkpoints)<len(SCALES) and SCALES[len(checkpoints)]<hole:
            checkpoints.append(stats(points, triples, SCALES[len(checkpoints)]))
    checked = fft_profile(points, 3*n)
    assert np.array_equal(triples, checked) and checked[:n+1].min() >= 1
    return dict(theta=theta, budget=budget, steps=chosen, first_cover=checkpoints,
                final=[stats(points, checked, s) for s in SCALES if s <= n])


def grain(j):
    phase = math.isqrt(2*(j+1)**2)-math.isqrt(2*j*j)-1
    return math.isqrt(2*j**6)+phase


def mahler_check():
    rows=[]
    for m in (128,1024,8192):
        bins=Counter()
        for t in range(1,m):
            if 9*t**3>=m**3:
                break
            a,b,c=9*t**4,3*t*m**3-9*t**4,m**4-9*t**3*m
            assert a**3+b**3+c**3==m**12 and min(a,b,c)>0
            bins[grain(a)+grain(b)+grain(c)]+=1
        assert len(bins)<=6
        rows.append(dict(m=m, ordered_witnesses=sum(bins.values()), occupied=len(bins),
                         max_certified=max(bins.values()), target=max(bins,key=bins.get)))
    return rows


def arithmetic():
    n = 1000000
    points = set()
    j = 0
    while True:
        center = math.isqrt(2*j**6)  # floor(sqrt(2)*j^3)
        if center > n:
            break
        base = grain(j)
        points.update(base+k for k in range(3) if base+k <= n)
        j += 1
    p = sorted(points)
    r = fft_profile(p, n)
    return [stats(p, r, s) for s in SCALES+[300000,n]]


if __name__ == '__main__':
    result = dict(greedy=[greedy(100000, theta, b) for theta,b in [(0.06,32),(0.18,32),(0.18,96),(0.18,0)]],
                  arithmetic=arithmetic(), mahler=mahler_check())
    (HERE/'construct.json').write_text(json.dumps(result, indent=1))
