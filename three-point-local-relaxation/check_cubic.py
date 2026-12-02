#!/usr/bin/env python3
"""Independently check a sparse integer cubic on the original GE5 rows (K=3)."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np


def distinct(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate row key {key!r}")
        obj[key] = value
    return obj


def read_certificate(path, n):
    data = json.loads(path.read_text(), object_pairs_hook=distinct)
    if not isinstance(data, dict):
        raise ValueError("certificate must be an object of rows")
    rows, totals = {}, {}
    for key, terms in data.items():
        s = int(key)
        if str(s) != key or not 1 <= s <= n or not isinstance(terms, list):
            raise ValueError(f"invalid row {key!r} for N={n}")
        row = {}
        for mask, coeff in terms:
            if (type(mask) is not int or mask < 0 or mask.bit_length() > s or mask.bit_count() > 3
                    or mask in row or type(coeff) is not int or not coeff):
                raise ValueError(f"invalid term in row {s}: {(mask, coeff)}")
            row[mask] = coeff
            totals[mask] = totals.get(mask, 0) + coeff
        rows[s] = row
    constant = totals.pop(0, 0)
    for mask, total in totals.items():
        if total:
            raise ValueError(f"mask {mask} has nonzero coefficient sum {total}")
    if constant >= 0:
        raise ValueError(f"constant sum must be negative, got {constant}")
    return rows, constant


def layout(s):
    """Keep each complementary pair on one side of the block boundary."""
    groups = [((s,), 2)]
    for a in range(1, (s + 1) // 2):
        groups.append(((a, s - a), 2))
    if s % 2 == 0:
        groups.append(((s // 2,), 1))
    order, parts = [], [[], []]
    k = 0
    for points, multiplicity in groups:
        start = len(order)
        order.extend(points)
        high = len(order) > 16
        if not high:
            k = len(order)
        pos = start - k if high else start
        group_mask = ((1 << len(points)) - 1) << pos
        parts[int(high)].append((group_mask, multiplicity))
    return order, k, parts


def encode_coefficients(row, order, k):
    """Permute coordinates and split large signed coefficients into exact base-2 limbs."""
    low_mask = (1 << k) - 1
    highs, lows, coeffs = [], [], []
    for mask, w in row.items():
        perm = sum(1 << t for t, i in enumerate(order) if mask & (1 << (i - 1)))
        highs.append(perm >> k)
        lows.append(perm & low_mask)
        coeffs.append(w)
    if sum(map(abs, coeffs)) < 1 << 63:
        limbs, shift = [np.array(coeffs, dtype=np.int64)], 0
    else:
        # Each limb sum has magnitude < 2^62, leaving room for the incoming carry.
        shift = 62 - len(coeffs).bit_length()
        base = 1 << shift
        limbs = []
        for offset in range(0, max(abs(w).bit_length() for w in coeffs), shift):
            digits = [((abs(w) >> offset) % base) * (1 if w > 0 else -1) for w in coeffs]
            limbs.append(np.array(digits, dtype=np.int64))
    return (np.array(highs, dtype=np.int64 if len(order) - k <= 63 else object),
            np.array(lows, dtype=np.intp), limbs, shift)


def block_signs(active, lows, limbs, shift, k):
    """For a fixed upper assignment evaluate every lower assignment by subset sums."""
    carry = None
    for i, digits in enumerate(limbs):
        values = np.zeros(1 << k, dtype=np.int64)
        np.add.at(values, lows, digits[active])
        for t in range(k):
            view = values.reshape(-1, 2, 1 << t)
            view[:, 1, :] += view[:, 0, :]
        if carry is not None:
            values += carry
        if i + 1 < len(limbs):
            carry = values >> shift
    # Lower base digits are nonnegative remainders. The top signed limb gives the sign.
    return values < 0


def check_row(m, s, row):
    order, k, (low_groups, high_groups) = layout(s)
    low = np.arange(1 << k, dtype=np.int64)
    low_r = np.zeros(len(low), dtype=np.int32)
    for mask, multiplicity in low_groups:
        low_r += multiplicity * ((low & mask) == mask)
    floor = int(s >= m)
    allowed = [(low_r + r >= floor) & (low_r + r <= 3) for r in range(4)]
    sizes = [int(np.count_nonzero(a)) for a in allowed]
    highs, lows, limbs, shift = encode_coefficients(row, order, k)
    checked = 0
    for upper in range(1 << (s - k)):
        r = sum(mult for group, mult in high_groups if upper & group == group)
        if r > 3:
            continue
        checked += sizes[r]
        if not row or not sizes[r]:
            continue
        active = (highs & upper) == highs
        bad = allowed[r] & block_signs(active, lows[active], limbs, shift, k)
        if bad.any():
            packed = (upper << k) | int(np.flatnonzero(bad)[0])
            atom = sum(1 << (i - 1) for t, i in enumerate(order) if packed & (1 << t))
            score = sum(w for mask, w in row.items() if atom & mask == mask)
            representations = r + int(low_r[packed & ((1 << k) - 1)])
            raise ValueError(f"negative row {s}, atom mask {atom}, r={representations}, value={score}")
    return checked


def verify(m, n, path):
    if m < 1 or n < 1:
        raise ValueError("M and N must be positive")
    rows, constant = read_certificate(path, n)
    allowed = sum(check_row(m, s, rows.get(s, {})) for s in range(1, n + 1))
    return dict(M=m, N=n, terms=sum(map(len, rows.values())), constant=constant,
                coefficient_bits=max(abs(w).bit_length() for row in rows.values() for w in row.values()),
                boolean=(1 << (n + 1)) - 2, allowed=allowed)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('M', type=int)
    cli.add_argument('N', type=int)
    cli.add_argument('certificate', type=Path)
    args = cli.parse_args()
    try:
        result = verify(args.M, args.N, args.certificate)
    except (OSError, ValueError, TypeError) as e:
        cli.exit(1, f"check_cubic: {e}\n")
    print(json.dumps(dict(status='verified', **result)))


if __name__ == '__main__':
    main()
