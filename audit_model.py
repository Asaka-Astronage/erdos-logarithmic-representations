"""Exact counts for two finite reductions of Theorem L. Run from any directory."""

import hashlib
import json
import math
import os
import random
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"
import numpy as np


# The convolution has nonnegative coefficients smaller than MOD. A single
# number-theoretic transform recovers the exact integer coefficients.
MOD = 998244353
ROOT = 3


def roots_of_unity(length, inverse):
    root = pow(ROOT, (MOD - 1) // length, MOD)
    if inverse:
        root = pow(root, -1, MOD)
    twiddle = np.empty(length // 2, dtype=np.int64)
    twiddle[0] = 1
    size = 1
    while size < len(twiddle):
        twiddle[size:2*size] = twiddle[:size] * root % MOD
        root = root * root % MOD
        size *= 2
    return twiddle


def transform(values, inverse=False):
    length = len(values)
    twiddle = roots_of_unity(length, inverse)
    width = 2 if inverse else length
    while 2 <= width <= length:
        blocks = values.reshape(-1, width)
        half = width // 2
        left = blocks[:, :half].copy()
        right = blocks[:, half:]
        factors = twiddle[::length // width]
        if inverse:
            weighted = right * factors % MOD
            blocks[:, :half] = (left + weighted) % MOD
            right[:] = (left - weighted) % MOD
        else:
            blocks[:, :half] = (left + right) % MOD
            right[:] = ((left - right) * factors) % MOD
        width = width * 2 if inverse else width // 2
    if inverse:
        values[:] = values * pow(length, -1, MOD) % MOD


def convolution(a, b=None):

    same = b is None
    if same:
        b = a
    bound = min(int(a.sum()) * int(b.max()), int(b.sum()) * int(a.max()))
    assert bound < MOD and a.min() >= 0 and b.min() >= 0
    size = len(a) + len(b) - 1
    length = 1 << (size - 1).bit_length()
    assert length >= 2 and (MOD - 1) % length == 0
    first = np.zeros(length, dtype=np.int64)
    first[:len(a)] = a
    transform(first)
    if same:
        first[:] = first * first % MOD
    else:
        second = np.zeros_like(first)
        second[:len(b)] = b
        transform(second)
        first[:] = first * second % MOD
    transform(first, inverse=True)
    assert first[size:].sum() == 0
    result = first[:size]
    assert result.sum() == int(a.sum()) * int(b.sum())
    return result


def inverse_mod(matrix, p):
    rows = np.concatenate((matrix, np.eye(len(matrix), dtype=np.int64)), axis=1)
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i, col] % p), None)
        if pivot is None:
            return None
        rows[[col, pivot]] = rows[[pivot, col]]
        rows[col] = rows[col] * pow(int(rows[col, col]), -1, p) % p
        for i in range(len(rows)):
            if i != col:
                rows[i] = (rows[i] - rows[i, col] * rows[col]) % p
    inverse = rows[:, len(rows):]
    assert np.array_equal(matrix @ inverse % p, np.eye(len(rows), dtype=np.int64))
    return inverse


def curves(p):
    excluded = {(-x) % p for x in (1, 3, pow(3, -1, p))}
    omega = next(i for i in range(1, p) if i not in excluded
                 and pow(i, (p - 1) // 2, p) == p - 1)
    theta = 2 * omega * pow(1 + omega, -1, p) % p
    return sorted({(x, a*x*x % p) for x in range(p) for a in (1, omega, theta)})


def draw_stage(p, d, rng):
    gamma = curves(p)
    dimension = 2*d
    inverse = None
    while inverse is None:
        matrix = np.array([[rng.randrange(p) for _ in range(dimension)]
                           for _ in range(dimension)], dtype=np.int64)
        inverse = inverse_mod(matrix, p)
    prefixes = [()]
    for _ in range(d):
        children = []
        for prefix in prefixes:
            shift = rng.randrange(p)
            children.extend(prefix + (x, (y + shift) % p) for x, y in gamma)
        prefixes = children
    vectors = np.array(prefixes) @ inverse.T % p
    powers = p ** np.arange(dimension, dtype=np.int64)
    labels = vectors @ powers
    corrections = [-sum(bit*power for bit, power in zip(bits, powers[1:]))
                   for bits in product(range(2), repeat=dimension-1)]
    residues = np.unique(np.concatenate([(labels+b) % (p**dimension) for b in corrections]))
    return vectors, residues


def indicator(entries, size):
    result = np.zeros(size, dtype=np.int64)
    result[entries] = 1
    return result


def fold_mod(profile, modulus):
    result = profile[:modulus].copy()
    result[:len(profile)-modulus] += profile[modulus:]
    return result


def group_profile(vectors, p):
    powers = p ** np.arange(vectors.shape[1], dtype=np.int64)
    counts = np.zeros(p**len(powers), dtype=np.int64)
    for point in vectors:
        # The indices in one row are distinct by injectivity of translation.
        counts[((point + vectors) % p) @ powers] += 1
    assert counts.sum() == len(vectors)**2
    return counts


def verify_mixed_transfer(old_weights, vectors, p, residues):
    """Check both directions of the mixed transfer on every residue t."""
    dimension = vectors.shape[1]
    modulus = p**dimension
    powers = p ** np.arange(dimension, dtype=np.int64)
    # Axis i is digit i (little endian). Rolling the old array by u
    # computes the summand e = v-u for every group target simultaneously.
    grid = old_weights.reshape((p,)*dimension, order="F")
    weighted = np.zeros_like(grid)
    unweighted = np.zeros_like(grid)
    occupied = (grid > 0).astype(np.int64)
    axes = tuple(range(dimension))
    for u in vectors:
        weighted += np.roll(grid, tuple(u), axis=axes)
        unweighted += np.roll(occupied, tuple(u), axis=axes)
    weighted = weighted.ravel(order="F")
    unweighted = unweighted.ravel(order="F")
    actual = fold_mod(convolution(old_weights, indicator(residues, modulus)), modulus)
    assert np.all(weighted <= actual)
    t = np.arange(modulus, dtype=np.int64)
    digits = (t[:,None] // powers) % p
    all_bits = list(product(range(2), repeat=dimension-1))
    carry_sum = np.zeros(modulus, dtype=np.int64)
    for incoming in all_bits:
        v = ((digits - np.array((0,)+incoming)) % p) @ powers
        carry_sum += unweighted[v]
    upper = np.zeros(modulus, dtype=np.int64)
    for bits in all_bits:
        delta = -int(np.array(bits) @ powers[1:])
        upper += carry_sum[(t-delta) % modulus]
    upper *= old_weights.max()
    assert np.all(actual <= upper)
    return {"residues_checked": modulus, "distinct_old_residues": int(occupied.sum()),
            "max_old_multiplicity": int(old_weights.max()),
            "weighted_group_max": int(weighted.max()), "actual_cyclic_max": int(actual.max()),
            "carry_majorant_max": int(upper.max())}


def direct_count(left, right_set, target):
    return sum(target - int(x) in right_set for x in left)


def peak(profile, left, right):
    part = profile[left:right+1]
    n = left + int(part.argmax())
    t = np.arange(left, right+1, dtype=np.float64)
    scale = np.log(t) / np.log(np.log(t))
    normal = part / scale
    ratio_i = int(normal.argmax())
    return {
        "interval": [left, right], "holes": int(np.count_nonzero(part == 0)),
        "minimum": int(part.min()), "max_r": int(profile[n]), "first_argmax": n,
        "log_over_loglog_at_argmax": round(float(scale[n-left]), 6),
        "ratio_at_argmax": round(float(normal[n-left]), 6),
        "largest_ratio": round(float(normal[ratio_i]), 6), "ratio_argmax": left+ratio_i,
    }


def run_chain(primes, d, height, seed):
    rng = random.Random(seed)
    old = np.array([], dtype=np.int64)
    records = []
    first_covered = 3 * primes[0]**(2*d)
    for p in primes:

        modulus = p**(2*d)
        weights = np.bincount(old % modulus, minlength=modulus)
        best = None
        scores = []
        for trial in range(3 if len(old) else 1):
            vectors, labels = draw_stage(p, d, rng)
            label_mask = indicator(labels, modulus)
            if len(old):
                mixed = fold_mod(convolution(weights, label_mask), modulus)
                score, residue = int(mixed.max()), int(mixed.argmax())
            else:
                score, residue = 0, 0
            scores.append(score)
            if best is None or score < best[0]:
                best = (score, trial, residue, vectors, labels)
        score, trial, residue, vectors, labels = best
        cyclic = fold_mod(convolution(indicator(labels, modulus)), modulus)
        group = group_profile(vectors, p)
        assert group.min() >= 1 and group.max() <= 18**d and cyclic.min() >= 1
        stage = np.concatenate([labels + h*modulus for h in range(1, height+2)])
        stage_set = set(stage.tolist())
        own_lower, own_upper = 3*modulus, (2*height+3)*modulus-1
        own_profile = convolution(indicator(stage, (height+2)*modulus))
        assert own_profile[own_lower:own_upper+1].min() > 0
        if len(old):
            assert own_lower <= records[-1]["own_window"][1]+1
            low = int(old[-1])+modulus
            high = int(old[0])+(height+2)*modulus-1
            assert high-low+1 >= modulus
            witness = low+(residue-low) % modulus
            assert witness <= high and direct_count(old, stage_set, witness) == score
        else:
            witness = None
        joined = np.union1d(old, stage)
        joined_set = set(joined.tolist())
        union_profile = convolution(indicator(joined, (height+2)*modulus))
        summary = peak(union_profile, first_covered, own_upper)
        all_peak_n = int(union_profile.argmax())
        brute_pairs = 0
        if d == 1 and not len(old):
            # Here all ordered pairs fit easily in a direct, independent check.
            direct = np.zeros_like(union_profile)
            for a in joined:
                direct[a+joined] += 1
            assert np.array_equal(direct, union_profile)
            brute_pairs = len(joined)**2
        assert sum(union_profile % 2) == len(joined)
        assert np.all(union_profile[2*joined] % 2 == 1)
        for n in {first_covered, own_lower, own_upper, summary["first_argmax"],
                  summary["ratio_argmax"], all_peak_n}:
            assert direct_count(joined, joined_set, n) == union_profile[n]
        assert summary["holes"] == 0
        records.append({
            "p": p, "M": modulus, "size_U": len(vectors), "size_C": len(labels),
            "group_min_max": [int(group.min()), int(group.max())],
            "cyclic_min_max": [int(cyclic.min()), int(cyclic.max())],
            "own_window": [own_lower, own_upper],
            "own_window_min": int(own_profile[own_lower:own_upper+1].min()),
            "own_global_max": int(own_profile.max()), "size_stage": len(stage),
            "overlap_with_old": len(old)+len(stage)-len(joined), "union_size": len(joined),
            "mixed_candidate_peaks": scores, "chosen_trial_zero_based": trial,
            "mixed_max_one_direction": score, "mixed_witness_n": witness,
            "joined_window": summary, "global_max": int(union_profile[all_peak_n]),
            "global_first_argmax": all_peak_n,
            "direct_all_target_ordered_pairs_if_checked": brute_pairs,
            "union_sha256_little_endian_i64": hashlib.sha256(joined.astype("<i8").tobytes()).hexdigest(),
        })
        if (d, p) in ((1, 67), (2, 13)):

            records[-1]["mixed_transfer"] = verify_mixed_transfer(weights, vectors, p, labels)
        old = joined
    return {"d": d, "L": height, "seed": seed, "stages": records}


def projection_test():
    # Uniform random codimension-two kernel in F_3^4, via all two-spaces.
    p = 3
    points = list(product(range(p), repeat=4))
    def vector_sum(a, b, i=1, j=1):
        return tuple((i*x+j*y) % p for x,y in zip(a,b))
    kernels = set()
    for a, b in combinations(points[1:], 2):
        if b == vector_sum(a,a):
            continue
        kernels.add(frozenset(vector_sum(a,b,i,j) for i,j in product(range(p),repeat=2)))
    D = points[1:5] + [points[i] for i in (10, 20, 30, 40, 70)]
    triples = [pair for a in D for b in D if b != a for c in D if c != a
               for pair in [(vector_sum(b,a,1,-1), vector_sum(c,a,1,-1))]
               if pair[1] not in (pair[0], vector_sum(pair[0],pair[0]))]
    total_energy = Fraction(0)
    triple_hits = 0
    for kernel in kernels:
        fibers = Counter(min(vector_sum(point,t) for t in kernel) for point in D)
        total_energy += sum(v*v for v in fibers.values()) - Fraction(len(D)**2, p**2)
        triple_hits += sum(x in kernel and y in kernel for x,y in triples)
    pair_prob = Fraction(p**2-1, p**4-1)
    triple_prob = pair_prob * Fraction(p**2-p, p**4-p)
    expected_energy = len(D) + len(D)*(len(D)-1)*pair_prob - Fraction(len(D)**2, p**2)
    assert total_energy / len(kernels) == expected_energy <= len(D)
    assert Fraction(triple_hits, len(kernels)*len(triples)) == triple_prob
    return {"field": p, "ambient_dimension": 4, "kernel_count": len(kernels),
            "w": len(D), "noncollinear_ordered_triples": len(triples),
            "mean_squared_discrepancy_sum": str(expected_energy),
            "pair_collision_probability": str(pair_prob), "triple_collision_probability": str(triple_prob)}


def terminal_test():
    # Three different parents. Within each parent all first two suffix
    # planes are constant; the third traces an affine line as t ranges over F_p.
    p = 11
    gamma = set(curves(p))
    joint = Counter({0: 1})
    answers = []
    for i in range(3):
        law = Counter()
        for a,b,c in product(range(p), repeat=3):
            hits = 0
            if (1, -a % p) in gamma and (2, -b % p) in gamma:
                hits = sum((t, ((i+1)*t+i-c) % p) in gamma for t in range(p))
            law[hits] += 1
        assert max(law) <= 6
        assert Fraction(sum(k*v for k,v in law.items()), p**3) <= p*Fraction(3,p)**3
        new_joint = Counter()
        for x,m in joint.items():
            for y,n in law.items():
                new_joint[x+y] += m*n
        joint = new_joint
        answers.append(dict(sorted(law.items())))
    den = p**9
    mu = Fraction(sum(k*v for k,v in joint.items()), den)
    assert sum(joint.values()) == den
    for z in range(1, max(joint)+1):
        if z > mu:
            # Histogram entries are exact. Only the comparison with the real
            # expression in (L2) is evaluated in floating point.
            actual = sum(v for k,v in joint.items() if k >= z) / den
            assert actual <= (math.e*float(mu)/z)**(z/6) + 1e-14
    return {"p": p, "three_parent_histograms": answers, "joint_denominator": den,
            "joint_mean": str(mu), "maximum": max(joint),
            "joint_histogram": dict(sorted(joint.items()))}


def main():

    test = np.array([1,0,3,1,0,2,4], dtype=np.int64)
    other = np.array([2,1,0,0,1], dtype=np.int64)
    assert np.array_equal(convolution(test, other), np.convolve(test,other))
    assert np.array_equal(convolution(test), np.convolve(test,test))
    result = {"projection": projection_test(), "terminal": terminal_test(), "chains": []}
    for args in [([17,67,257], 1, 24, 20261129), ([11,13,17,19], 2, 4, 1989)]:
        result["chains"].append(run_chain(*args))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
