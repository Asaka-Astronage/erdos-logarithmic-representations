"""Angle counts for independently perturbed quadratic centers with four small widths."""
from blocks import ROOT, SEED, STOP, count_angles, summarize, write_table
from compare_shifts import raw
import csv
import math
import os
import random
import numpy as np


def intervals(shift, width, stop):
    next_available = 0
    i = 0
    while True:
        q = max(raw(i,shift), next_available)
        if q > stop:
            break
        if width == "log^2":
            b = int(math.log(2+i)**2)
        elif width == "i^1/4":
            b = math.isqrt(math.isqrt(i))
        elif width == "i^3/4":
            b = math.isqrt(math.isqrt(i**3))
        else:
            b = 2
        b = max(1,b)
        yield q, b
        next_available = q+b
        i += 1



def points(shift, width):
    rng = random.Random(SEED)
    vals = [q+rng.randrange(b) for q,b in intervals(shift, width, STOP)]
    return np.array([v for v in vals if v <= STOP])


def mean_curve(shift, width, stop):
    blocks = list(intervals(shift, width, stop))
    marginals = np.zeros(stop+1)
    for q,b in blocks:
        marginals[q:q+b] = 1/b
    length = 1 << (2*stop).bit_length()
    transform = np.fft.rfft(marginals, length)
    curve = np.fft.irfft(transform**2, length)[:stop+1].copy()/2
    for q,b in blocks:
        if 2*q > stop:
            break
        # Remove pairs of independent copies from the same block, then restore diagonals.
        t = np.arange(min(2*b-1,stop-2*q+1))
        curve[2*q+t] -= np.minimum(t+1,2*b-1-t)/(2*b*b)
        curve[2*q:min(2*q+2*b,stop+1):2] += 1/b
    # Independent overlap count, for the first 256 heights.
    n = np.arange(256)
    direct = np.zeros(len(n))
    for j,(y,by) in enumerate(blocks):
        if y > n[-1]:
            break
        direct += ((n%2==0) & (n>=2*y) & (n<2*(y+by)))/by
        for x,bx in blocks[:j]:
            ways = np.minimum(x+bx-1,n-y)-np.maximum(x,n-y-by+1)+1
            direct += np.maximum(ways,0)/(bx*by)
    assert np.max(np.abs(direct-curve[:len(n)])) < 1e-10
    assert curve.min() > -1e-10
    return np.maximum(curve, 0)



if __name__ == "__main__":
    if os.getloadavg()[0] > 18:
        raise SystemExit("Load average exceeds 18")
    output = []
    deviations = []
    for shift in ("0", "sqrt(2)"):
        for width in ("2", "i^1/4", "log^2", "i^3/4"):
            counts = count_angles(points(shift, width))
            output.extend(summarize(counts,4,(shift,width,4,SEED)))
            curve = mean_curve(shift,width,2**20-1)
            for exp in (14,17,20):
                lo, hi = 2**(exp-1), 2**exp-1
                sample = curve[lo:hi+1]
                residual = sample-math.pi/2
                deviations.append((shift,width,lo,hi,float(sample.mean()),
                                   float(np.abs(residual).mean()),float(np.sqrt((residual**2).mean())),
                                   float(sample.min()),float(sample.max())))
    # The constant-width rows use Poisson numbers as a comparison only.
    write_table("jitter_poisson.csv", ("shift","width","c_denominator","seed"), output)
    with (ROOT/"tables/jitter_expectations.csv").open("w",newline="") as f:
        writer = csv.writer(f)
        writer.writerow(("shift","width","lo","hi","mean","mean_absolute_deviation",
                         "root_mean_square_deviation","min_expectation","max_expectation"))
        writer.writerows(deviations)
