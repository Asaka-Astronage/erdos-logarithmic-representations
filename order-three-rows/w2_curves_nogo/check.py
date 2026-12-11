"""Exact checks for REPORT.md. Run with the research venv and one thread."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "w1_construct"))
from bench import array, curve_k, sum_counts, zeros


def nodal(p):
    d = -3

    def times(x, y):
        a, b = x
        c, e = y
        return (a*c+d*b*e) % p, (a*e+b*c) % p

    def cubed(x):
        return times(times(x, x), x)

    def key(x):
        a, b = x
        return a*pow(b, -1, p) % p if b else p

    reps = [(1, 0)] + [(i, 1) for i in range(p)]
    cubes = {key(cubed(x)) for x in reps}
    unused = set(range(p+1))
    colors = []
    for h in reps:
        if key(h) in unused:
            colors.append(h)
            unused -= {key(times(h, q)) for q in reps if key(q) in cubes}
    assert len(colors) == 3 and not unused
    c = colors[1]
    t = np.arange(p)
    curves, tangents = [], []
    for i, h in enumerate(colors):
        der = []
        for x in range(p):
            u = times(h, cubed((x, 1)))
            norm = (u[0]**2-d*u[1]**2) % p
            speed = x*x-d if i == 1 else 1
            der.append([speed*k % p for k in
                        (norm*u[0], norm*u[1], times(c, cubed(u))[0])])
        der = np.array(der)
        degree = 11 if i == 1 else 9
        # Newton interpolation, followed by termwise integration modulo p.
        coefs = np.zeros((degree+1, 3), dtype=np.int64)
        basis = np.array([1])
        for j in range(degree+1):
            val = sum(pow(j, k, p)*coefs[k] for k in range(j+1)) % p
            denom = 1
            for k in range(1, j+1):
                denom = denom*k % p
            coefs[:j+1] += basis[:, None]*((der[j]-val)*pow(denom, -1, p) % p)
            coefs %= p
            basis = np.convolve(basis, [-j, 1]) % p
        vals = np.zeros_like(der)
        deriv = np.zeros_like(der)
        for k, row in enumerate(coefs):
            u = np.array([pow(int(x), k, p) for x in t])[:, None]
            deriv = (deriv+u*row) % p
            vals = (vals+(u*t[:, None] % p)*row*pow(k+1, -1, p)) % p
        assert np.array_equal(deriv, der)
        curves.append(vals)
        tangents.append(der)
    return curves, tangents


def laurent(p):
    units = range(1, p)
    cubes = {pow(k, 3, p) for k in units}
    g = next(k for k in units if k not in cubes)
    h = [1, g, g*g % p]
    xi = next(k for k in range(2, p) if pow(k, 5, p) == 1)
    for ell in units:
        if (-ell) % p in cubes:
            continue
        curves, directions = [], []
        for i, coeff in enumerate(h):
            e = int(i == 2)
            vals, ders = [], []
            for x in units:
                z = coeff*pow(x, 3, p) % p
                ders.append([pow(x, e, p)*u % p for u in
                             (1, z, z*z+ell*pow(z, -1, p))])
                def term(k):
                    return pow(x, k+e+1, p)*pow(k+e+1, -1, p) % p
                vals.append([term(0), coeff*term(3) % p,
                             (coeff**2*term(6)+ell*pow(coeff, -1, p)*term(-3)) % p])
            curves.append(np.array(vals))
            directions.append(np.array(ders))
        chords = [(c[0]-c[j-1]) % p for c,j in zip(curves, (p-1,p-1,xi))]
        assert all(d[1] == 0 for d in chords)
        def det(a, b):
            return int(a[0]*b[2]-a[2]*b[0]) % p
        denom = pow(det(chords[0], chords[1]), -1, p)
        scales = [-det(chords[2], chords[1])*denom % p,
                  -det(chords[0], chords[2])*denom % p, 1]
        if min(scales) == 0:
            continue
        assert np.all(sum(s*d for s,d in zip(scales, chords)) % p == 0)
        assert zeros(directions, p) == 0
        return [s*c % p for s,c in zip(scales, curves)]
    raise AssertionError("no admissible lambda")


def summarize(p, label, counts):
    print(p, label, int((counts == 0).sum()), int(counts.max()),
          int(counts @ counts), sep='\t')


def blowdown_certificate(p):
    """Cross-check the 1/24 sufficient test against all four images."""
    x, y, z = np.indices((p, p, p), dtype=np.int64)
    t = np.arange(p)
    curve = array(t, t*t, t**3) % p
    def inv(n):
        return pow(int(n) % p, -1, p)

    chi = np.array([0] + [1 if pow(k, (p-1)//2, p) == 1 else -1 for k in range(1, p)])
    def pure_sign(y, z):
        e2 = (x*x-y)*inv(2) % p
        e3 = (z-x*y+e2*x)*inv(3) % p
        disc = x*x*e2**2-4*e2**3-4*x**3*e3-27*e3**2+18*x*e2*e3
        return chi[disc % p]
    configs = witnesses = 0
    for a in range(1, p):
        b = -(3*a+1)*inv(2) % p
        if not b or chi[(-2*a-1) % p] != -1:
            continue
        other = curve*np.array([1,a,b]) % p
        q = 9*(x*x-y)**2+12*(1+a)*x*(-x**3+3*x*y-2*z)
        ys, zs, c = y*inv(a) % p, z*inv(b) % p, inv(a)
        lead = (1+3*c+2*inv(b)) % p
        assert lead
        candidate = (chi[q % p] == -1) & (pure_sign(y,z) == -1) & (pure_sign(ys,zs) == -1)
        for u in t:
            eq = lead*u**3-3*(1+c)*x*u*u+3*(x*x-ys)*u-x**3+3*x*ys-2*zs
            candidate &= (eq % p != 0)
        for slots in combinations_with_replacement((curve, other), 3):
            cnt = sum_counts(slots,p)
            assert not np.any(cnt[candidate.ravel()])
        witnesses += int(candidate.sum())
        configs += 1
    return configs, witnesses


def elliptic_pairs(p, degree, a, b):
    eps = next(e for e in range(2, p) if pow(e, (p-1)//2, p) == p-1)
    colors = []
    for e in (1, eps):
        colors.append(np.array([(x,y,x*x % p) for x in range(p) for y in range(p)
                                if (e*y*y-x**degree-a*x-b) % p == 0]))
    common_y = (set(colors[0][:,1]) & set(colors[1][:,1])) - {0}
    if degree == 3:
        assert common_y
    else:
        for color in colors:
            y_counts = np.bincount(color[:, 1], minlength=p)
            assert max(y_counts[1:]) >= 2
    masks = [sum_counts(parts,p) > 0 for parts in combinations_with_replacement(colors,3)]
    best_pair_miss = min(int((~(x | y)).sum()) for i,x in enumerate(masks) for y in masks[i+1:])
    return len(common_y), best_pair_miss, int((~np.logical_or.reduce(masks)).sum())


def main():
    print("p\tcase\tmiss\tmax\tsum_squares")
    for p in (17, 23, 29, 41, 47, 59, 71):
        t = np.arange(p)
        moment = array(t, t*t, t**3) % p
        parts, tangents = nodal(p)
        assert zeros(tangents, p) == 0
        summarize(p, 'nodal', sum_counts(parts, p))
        a = next(a for a in range(2, p) if (3*a+1) % p and
                 pow((-2*a-1) % p, (p-1)//2, p) == p-1)
        b = -(3*a+1)*pow(2, -1, p) % p
        other = moment*np.array([1, a, b]) % p
        counts = sum_counts([moment, moment, other], p)
        assert counts.max() <= 4
        # Compute the deduplicated union histogram and check its support by type.
        union = np.unique(np.concatenate([moment, other]), axis=0)
        full = sum_counts([union]*3, p)
        support = np.zeros(p**3, dtype=bool)
        for slots in combinations_with_replacement([moment, other], 3):
            support |= sum_counts(slots, p) > 0
        assert np.array_equal(support, full > 0)
        summarize(p, f'blowdown(a={a})', full)
        first = sum_counts([2*moment % p, 2*moment % p, moment], p)
        second = sum_counts([moment, moment, 3*moment % p], p)
        summarize(p, 'shared_branch_pair', first+second)
        eps = next(k for k in range(2, p) if pow(k, (p-1)//2, p) == p-1)
        pts = [(x,y,x*x % p) for x in range(p) for y in range(p)
               if any((e*y*y-x**3+x) % p == 0 for e in (1, eps))]
        ec = np.array(pts)
        full = sum_counts([ec]*3, p)
        summarize(p, f'elliptic(eps={eps})', full)
        E = [array(t, sign*t*t, t**3+k*t) % p for sign,k in [(1,1),(1,4),(-1,9)]]
        pair = sum_counts(curve_k(p), p) + sum_counts(E, p)
        summarize(p, 'K_plus_E2_colored', pair)

    for p in (31, 61, 151):
        summarize(p, 'laurent9', sum_counts(laurent(p), p))


if __name__ == '__main__':
    if sys.argv[1:] == ['--signs']:
        print('p\tadmissible_a\tcumulative_certified_holes')
        for p in (13, 17, 19, 23, 31, 37, 41):
            print(p, *blowdown_certificate(p), sep='\t')
    elif sys.argv[1:] == ['--elliptic']:
        print('p\tdegree\ta\tb\tcommon_nonzero_y\tbest_pair_misses\tfull_union_misses')
        for p in (31, 37, 41, 43, 59, 61, 71, 73):
            for a, b in ((0,1), (-1,0), (1,1)):
                if (4*a**3+27*b*b) % p:
                    print(p, 3, a, b, *elliptic_pairs(p, 3, a, b), sep='\t')
            for a, b in ((0, 1), (1, 1)):
                if (256*b**3-27*a**4) % p:
                    print(p, 4, a, b, *elliptic_pairs(p, 4, a, b), sep='\t')
    else:
        main()
