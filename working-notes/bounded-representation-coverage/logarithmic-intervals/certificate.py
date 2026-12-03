"""Exact two-row expansion and endpoint error for a fixed log interval."""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial

LAG = ((1,), (Q(-1, 4), 1), (Q(3, 16), Q(-3, 2), 1))
ROWS = (((37, 12, 0), (12, 48, 32), (0, 32, 0)),
        ((0, 16, 0), (-16, 0, 32), (0, -32, 0)))


def add(poly, term, value):
    poly[term] += value
    if not poly[term]:
        del poly[term]


def power_sum(n):
    # s^n+v^n expressed in S=s+v, V=sv. Degrees here are at most two.
    return ({(0, 0): 2}, {(1, 0): 1}, {(2, 0): 1, (0, 1): -2})[n]


def symmetric_product(i, j):
    result = defaultdict(Q)
    for k, ck in enumerate(LAG[i]):
        for l, cl in enumerate(LAG[j]):
            for (a, b), w in power_sum(abs(k-l)).items():
                add(result, (a, b + min(k, l)), Q(ck * cl * w, 2))
    return result


def norm_w_sq(i, a):
    k = 2*a + 4*i
    return Q(49 * factorial(k), 2**(k + 4*i))


def norm_u_sq(a):
    return 4 * factorial(2*a)


def moment(base, a, b, norm_left, norm_right):
    factor, error = Q(1), Q(0)
    # Each step first raises the left derivative, then (after a steps) the right.
    for n in range(a + b):
        left = min(a, n)
        right = n - left
        multiplier = (base + n) / 2
        endpoint_bound = Q(norm_left(left) + norm_right(right), 2)
        factor *= multiplier
        error = multiplier * error + endpoint_bound
    return factor, error


def rows():
    means = []
    expansion = defaultdict(Q)
    polys = {(i, j): symmetric_product(i, j) for i in range(3) for j in range(3)}
    for row in ROWS:
        entries = [(i, j, row[i][j]) for i in range(3) for j in range(3) if row[i][j]]
        mean_terms = defaultdict(Q)
        for i, j, w in entries:
            for a, c in enumerate(LAG[i]):
                for b, d in enumerate(LAG[j]):
                    add(mean_terms, (a, b), w*c*d)
            # Z_ij conjugate(Z_kl) = (Y_i Y_l) conjugate(Y_j Y_k).
            for k, l, z in entries:
                for (a, d), p in polys[i, l].items():
                    for (b, e), q in polys[j, k].items():
                        # The moments are real and conjugation interchanges the pairs.
                        key = tuple(sorted(((d, a), (e, b))))
                        add(expansion, key, w*z*p*q)
        mean_factor, mean_error = Q(0), Q(0)
        for (a, b), coefficient in mean_terms.items():
            f, h = moment(Q(1, 2), a, b, norm_u_sq, norm_u_sq)
            mean_factor += coefficient * f
            mean_error += abs(coefficient) * h
        means.append((mean_factor, mean_error))
    terms = defaultdict(Q)
    fourth_error = Q(0)
    for ((i, a), (j, b)), coefficient in expansion.items():
        f, h = moment(Q(1 + 2*i + 2*j), a, b,
                      lambda k: norm_w_sq(i, k), lambda k: norm_w_sq(j, k))
        add(terms, tuple(sorted((i, j))), coefficient * f)
        fourth_error += abs(coefficient) * h
    return means, dict(terms), fourth_error


def main():
    means, terms, fourth_error = rows()
    assert [m for m, e in means] == [43, 0] and terms == {(0, 0): 1701}
    mean_error = means[0][1]
    total_error = fourth_error + 2*43*4*mean_error
    kappa = Q(1849, 1701)
    deficit = 1 - (8 - kappa)**2/48
    cost = total_error / (1701*12)
    length = (2*cost/deficit).__ceil__()
    print("row means and errors", means)
    print("fourth coefficients", terms, "error", fourth_error)
    print("total error", total_error, "hole-average error", cost)
    print("deficit", deficit, "sufficient length", length)
    assert deficit == Q(609167, 138883248)
    assert deficit / 2 - Q(1, 2000) > Q(8, 10000)
    # e^8 > 2000 by its positive Taylor series.
    assert sum(Q(8**k, factorial(k)) for k in range(15)) > 2000


if __name__ == "__main__":
    main()
