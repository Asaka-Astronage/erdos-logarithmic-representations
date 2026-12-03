"""Finite checks of the Abel energy identity and the nested graph models."""
from array import array
from collections import Counter
from fractions import Fraction
import json
import math
import os
import random


def energy_identity():
    points = [0, 1, 5, 12, 20, 22, 35, 49, 57, 64, 85, 97]
    reps = Counter(a + b for a in points for b in points)
    errors = []
    for scale in (8, 32, 128):
        left = sum(math.exp(-n / scale) * (v * v - v) for n, v in reps.items())
        differences = {}
        for a in points:
            for b in points:
                if a != b:
                    d = a - b
                    differences[d] = differences.get(d, 0.0) + math.exp(-(a + b) / (2 * scale))
        right = sum(v * v for v in differences.values())
        errors.append(abs(left - right))
        assert math.isclose(left, right, rel_tol=1e-13)
    lam = 2.5
    minimum = (2 * math.exp(-7) / 7
               * (lam * math.sqrt(6 / (2 * math.pi)) * (1 - 1 / 48) - lam**2 / math.pi))
    maximum = math.sqrt(2) + 2 * math.sqrt(2 * lam**2 * math.exp(-6) / (6 * math.pi))
    lower = (2 * minimum / (math.sqrt(maximum**2 + 4 * minimum) + maximum))**2
    assert lower > 4e-9
    return dict(test='weighted difference identity and analytic constants',
                errors=errors, D_lower=minimum, C_upper=maximum, L_lower=lower)


def lower_integral():
    # Outward rational square roots. The remaining constants are rational
    # bounds for pi, exp(-1/20), and exp(1/8) from their elementary series.
    scale = 10**6

    def sqrt_floor(x):
        return Fraction(math.isqrt(x.numerator * scale**2 // x.denominator), scale)

    total = Fraction(0)
    for j in range(20, 72):
        t = Fraction(j, 8)
        root_below = sqrt_floor(Fraction(314, 100) * (t - Fraction(1, 20)))
        bracket = max(0, Fraction(9512, 10000) - Fraction(5, 2) / root_below)
        root_above = sqrt_floor(t + Fraction(1, 8)) + Fraction(1, scale)
        total += (Fraction(1, 8) * Fraction(10000, 11332)**(j+1)
                  * bracket**2 / root_above)
    gain = Fraction(123, 100)**2 * sqrt_floor(Fraction(1, 20)) * total / 8
    assert total > Fraction(13, 10000) and gain > Fraction(1, 20000)
    return dict(test='rational lower sums at 52 intervals',
                integral_lower=float(total), upper_density_gain_lower=float(gain))


def hesse_certificate():
    # Each key (a, i) denotes S**a * V**i in the polynomials of section 4.1.
    polynomials = {
        (0, 0): {(0, 0): 1},
        (0, 1): {(1, 0): Fraction(1, 2), (0, 0): Fraction(-1, 4)},
        (0, 2): {(2, 0): Fraction(1, 2), (0, 1): -1,
                 (1, 0): Fraction(-3, 4), (0, 0): Fraction(3, 16)},
        (1, 1): {(0, 1): 1, (1, 0): Fraction(-1, 4), (0, 0): Fraction(1, 16)},
        (1, 2): {(1, 1): Fraction(1, 2), (0, 1): Fraction(-5, 4),
                 (2, 0): Fraction(-1, 8), (1, 0): Fraction(9, 32),
                 (0, 0): Fraction(-3, 64)},
    }
    rows = [
        {(0, 0): 37, (0, 1): 12, (1, 0): 12, (1, 1): 48, (1, 2): 32, (2, 1): 32},
        {(0, 1): 16, (1, 0): -16, (1, 2): 32, (2, 1): -32},
    ]
    pair_weights = Counter()
    squared_means = 0
    for row in rows:
        mean = sum(weight * Fraction(math.factorial(2*i), 16**i)
                   for (i, j), weight in row.items() if i == j)
        squared_means += mean**2
        for (i, j), left in row.items():
            for (k, ell), right in row.items():
                # Z_ij conjugate(Z_kl) gives P_il paired with P_jk.
                pair = (tuple(sorted((i, ell))), tuple(sorted((j, k))))
                pair_weights[tuple(sorted(pair))] += left * right
    coefficients = Counter()
    for (ij, kl), weight in pair_weights.items():
        if not weight:
            continue
        for (a, u), x in polynomials[ij].items():
            for (b, v), y in polynomials[kl].items():
                degree = 2*u + 2*v
                moment = Fraction(math.factorial(degree+a+b),
                                  math.factorial(degree) * 2**(a+b))
                coefficients[tuple(sorted((u, v)))] += weight*x*y*moment
    assert squared_means == 1849
    assert {ij: value for ij, value in coefficients.items() if value} == {(0, 0): 1701}
    kappa = squared_means / coefficients[(0, 0)]
    threshold = 1 - (8 - kappa)**2 / 48
    assert threshold == Fraction(609167, 138883248)
    return dict(test='Hesse section 4.1 covariance rows', kappa=str(kappa),
                cap_seven_block_lower=str(threshold))


def counts(modulus, points):
    reps = array('H', [0]) * modulus
    for i, a in enumerate(points):
        reps[2 * a % modulus] += 1
        for b in points[i + 1:]:
            reps[(a + b) % modulus] += 2
    return reps


def nested_curves():
    # At each cyclic step include exactly p graph points above every parent.
    old_modulus = 1
    points = [0]
    previous = counts(old_modulus, points)
    rng = random.Random(80185)
    records = []
    for p in (7, 11, 13):
        colors = [a for a in (1, 2, 3) if a < p / 2]
        new_points = []
        for u in points:
            a, b, c = rng.choice(colors), rng.randrange(p), rng.randrange(p)
            for x in range(p):
                y = (a * x * x + b * x + c) % p
                new_points.append(u + old_modulus * (x + p * y))
        modulus = old_modulus * p * p
        assert modulus <= 10**7
        reps = counts(modulus, new_points)
        assert all(sum(reps[t::old_modulus]) == p * p * value for t, value in enumerate(previous))
        old_energy = sum(v * v for v in previous) / old_modulus
        energy = sum(v * v for v in reps) / modulus
        assert energy + 1e-10 >= old_energy + (p-1) / (p+1)
        records.append(dict(p=p, modulus=modulus, points=len(new_points),
                            coverage=sum(bool(r) for r in reps)/modulus,
                            max_rep=max(reps), second_moment=energy))
        previous, old_modulus, points = reps, modulus, new_points
    return dict(test='integer carry graph lifts, martingale and energy at each parent', records=records)


def one_step():
    # Compare actual cyclic children against the flat distribution at every target.
    p, q = 17, 9
    parents = [1, 4, 7, 8]
    curves = {u: (a, b, c) for u, a, b, c in ((1, 1, 2, 3), (4, 2, 0, 11),
                                              (7, 3, 8, 4), (8, 2, 1, 5))}
    points = [u + q * (x + p * ((a*x*x + b*x + c) % p))
              for u, (a, b, c) in curves.items() for x in range(p)]
    actual = counts(q * p * p, points)
    lut = [1 if d and pow(d, (p-1)//2, p) == 1 else -int(d != 0) for d in range(p)]
    checked = 0
    for v in range(q):
        for h in range(p):
            flat = [0] * p
            restored = [0] * p
            for u in parents:
                for w in parents:
                    if (u + w) % q != v:
                        continue
                    carry = (u + w) // q
                    a, b, c = curves[u]
                    d, e, f = curves[w]
                    H = (h - carry) % p
                    linear = (b - 2*d*H - e) % p
                    center = (d*H*H + e*H + c + f - linear**2 * pow(4*(a+d), -1, p)) % p
                    counted = [0] * p
                    for x in range(p):
                        y = (H-x) % p
                        z = (a*x*x+b*x+c+d*y*y+e*y+f) % p
                        counted[z] += 1
                        restored[(z + (x+y+carry)//p) % p] += 1
                    assert all(n == 1+lut[(a+d) % p]*lut[(z-center) % p]
                               for z, n in enumerate(counted))
                    flat = [n+m for n, m in zip(flat, counted)]
            assert all(n == actual[v + q * (h + p*z)] for z, n in enumerate(restored))
            assert sum(flat) == sum(restored)
            checked += p
    return dict(test='all cyclic targets and completed square with both carries', targets=checked)


if __name__ == '__main__':
    if os.getloadavg()[0] > 18:
        raise SystemExit('One-minute load exceeds 18. No computation started.')
    for verify in (energy_identity, lower_integral, hesse_certificate, one_step, nested_curves):
        print(json.dumps(verify()), flush=True)
