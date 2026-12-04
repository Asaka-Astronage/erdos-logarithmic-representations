"""Reproduce finite ordered representation counts for two fixed LCG grids."""
import argparse
import csv
import io
import math
import sys
from array import array
from pathlib import Path

N = 1 << 20
MOD = 1 << 31
BASE = Path(__file__).resolve().parent
# Numerators of c with denominator 20, seeds, random-integer normalizer.
GRIDS = [
    ([20, 30, 40, 60], range(1, 6), MOD),
    ([45, 47, 49, 51], range(21, 26), MOD - 1),
]


def floating_sample(numerator, seed, normalizer):
    c = numerator / 20
    points = [0]
    for n in range(1, N + 1):
        probability = c / math.sqrt(n)
        if probability >= 1:
            points.append(n)
        else:
            seed = (1103515245 * seed + 12345) % MOD
            if seed / normalizer < probability:
                points.append(n)
    return points


def integer_sample(numerator, seed, normalizer):
    points = [0]
    cutoff = (numerator * normalizer) ** 2
    for n in range(1, N + 1):
        if 400 * n <= numerator**2:
            points.append(n)
            continue
        seed = (1103515245 * seed + 12345) & (MOD - 1)
        if (20 * seed) ** 2 * n < cutoff:
            points.append(n)
    return points


def pair_counts(points):
    counts = array("H", [0]) * (2 * N + 1)
    for i, a in enumerate(points):
        counts[2*a] += 1
        for j in range(i):
            counts[a + points[j]] += 2
    return counts


def packed_counts(points):
    from gmpy2 import mpz

    # The coefficient of any fixed sum is at most len(points), below 2^16.
    digits = bytearray(2 * (N + 1))
    for a in points:
        digits[2*a] = 1
    polynomial = mpz.from_bytes(digits, "little")
    square = (polynomial * polynomial).to_bytes(2 * (2*N + 1), "little")
    counts = array("H")
    counts.frombytes(square)
    if sys.byteorder == "big":
        counts.byteswap()
    return counts


def tables(method):
    samples = [["c", "seed", "normalizer", "size", "max_A", "last_gap_through_2maxA",
                "holes_k18", "holes_k19", "max_r_k19", "sum_r_k19", "r_at_2N"]]
    bins = [["c", "seed", "k", "lo", "hi_exclusive", "holes", "max_r", "sum_r"]]
    for numerators, seeds, normalizer in GRIDS:
        for num in numerators:
            for seed in seeds:
                points = floating_sample(num, seed, normalizer)
                assert len(points) < 65536 and array("H").itemsize == 2
                if method == "packed":
                    integer_points = integer_sample(num, seed, normalizer)
                    assert points == integer_points
                    counts = packed_counts(integer_points)
                else:
                    counts = pair_counts(points)
                assert counts[0] == 1 and sum(counts) == len(points)**2
                last_gap = next((n for n in range(2*points[-1], -1, -1) if counts[n] == 0), -1)
                window = []
                for k in range(21):
                    lo, hi = 1 << k, 1 << (k + 1)
                    segment = counts[lo:hi]
                    metrics = (segment.count(0), max(segment), sum(segment))
                    bins.append([f"{num/20:.2f}", seed, k, lo, hi, *metrics])
                    if k in (18, 19):
                        window.append(metrics)
                samples.append([f"{num/20:.2f}", seed, normalizer, len(points), points[-1],
                                last_gap, window[0][0], *window[1], counts[2*N]])
    return {"samples.csv": samples, "dyadic.csv": bins}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--method", choices=("pairs", "packed"), default="pairs")
    parser.add_argument("--write", action="store_true", help="replace the two CSV tables")
    args = parser.parse_args()
    for name, rows in tables(args.method).items():
        stream = io.StringIO()
        csv.writer(stream, lineterminator="\n").writerows(rows)
        data = stream.getvalue().encode("ascii")
        if args.write:
            (BASE / name).write_bytes(data)
        elif (BASE / name).read_bytes() != data:
            raise SystemExit(f"{name} differs from the published table")
        print(f"{name}: {len(rows)-1} rows")


if __name__ == "__main__":
    main()
