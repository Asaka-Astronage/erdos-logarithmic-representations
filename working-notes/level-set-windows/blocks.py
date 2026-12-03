"""Empirical multiplicities by index angle for one-point-per-block quadratic models."""
import csv
import math
import os
import random
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

ROOT = Path(__file__).resolve().parent
STOP = 2**22 - 1
SEED = 2601130


def choose_points(denominator):
    series = []
    rng = random.Random(SEED)
    i = 0
    while i*i//denominator <= STOP:
        lo, hi = i*i//denominator, (i+1)**2//denominator
        if lo < hi:
            value = rng.randrange(lo, hi)
            if value <= STOP:
                series.append(value)
        i += 1
    return np.array(series)


def count_angles(series):
    counts = np.zeros((3, STOP+1), dtype=np.uint16)
    assert len(series) < np.iinfo(counts.dtype).max
    total_pairs = 0
    for i, value in enumerate(series):
        if 2*value > STOP:
            break
        end = np.searchsorted(series, STOP-value, side="right")
        j = np.arange(i, end)
        sums = value + series[i:end]
        distance = 9*(j-i)**2
        radius = i*i + j*j
        band = (distance > radius).astype(int) + (distance > 4*radius)
        counts[band, sums] += 1
        total_pairs += len(sums)
    assert counts.sum() == total_pairs
    return counts


def probabilities(mu):
    terms = [math.exp(-mu)*mu**m/math.factorial(m) for m in range(5)]
    return terms + [1-sum(terms)]


def summarize(counts, denominator, key):
    rows = []
    cuts = [0, 1/3, 2/3, 1]
    means = [denominator/2*(math.asin(b/math.sqrt(2))-math.asin(a/math.sqrt(2)))
             for a, b in zip(cuts, cuts[1:])]
    assert abs(sum(means)-math.pi*denominator/8) < 1e-12
    for exp in (16, 19, 22):
        lo, hi = 2**(exp-1), 2**exp-1
        bands = counts[:, lo:hi+1]
        for name, sample, mu in zip(("all","near","middle","far"),
                                    (bands.sum(axis=0), *bands),
                                    (sum(means), *means)):
            hist = np.bincount(np.minimum(sample,5).astype(np.intp), minlength=6)
            assert hist.sum() == hi-lo+1
            for m, (observed, prob) in enumerate(zip(hist, probabilities(mu))):
                rows.append([*key,lo,hi,name,str(m) if m<5 else "5+",
                             observed,observed/(hi-lo+1),prob,mu,int(sample.max())])
        all_hit = np.all(bands>0,axis=0)
        rows.append([*key,lo,hi,"joint","all_three_nonempty",
                     int(all_hit.sum()),all_hit.mean(),
                     math.prod(-math.expm1(-x) for x in means),"",""])
    return rows


def write_table(name, prefix, rows):
    with (ROOT/"tables"/name).open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow([*prefix,"lo","hi","angle","multiplicity","count","empirical_frequency",
                         "predicted_frequency","poisson_mean","sample_max"])
        writer.writerows(rows)


def main():
    if os.getloadavg()[0] > 18:
        raise SystemExit("Load average exceeds 18")
    rows = []
    for denominator in (4, 1):
        counts = count_angles(choose_points(denominator))
        rows.extend(summarize(counts, denominator, (denominator, SEED)))
    write_table("block_poisson.csv", ("c_denominator", "seed"), rows)


if __name__ == "__main__":
    main()
