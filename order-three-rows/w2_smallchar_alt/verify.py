"""Exact ordered sums, plane incidences, primitive Jacobians and carry checks."""
import argparse
import csv
import itertools
import math
import sys
from collections import Counter

import numpy as np


class Field:
    # Coefficients of the monic modulus, constant coefficient first.
    models = {25: (5, [2, 0]), 49: (7, [1, 0]), 125: (5, [1, 1, 0])}

    def __init__(self, q):
        p, low = self.models[q]
        k = len(low)
        self.q, self.p = q, p
        self.t = np.arange(q, dtype=np.int32)
        assert all((x**k + sum(c*x**i for i, c in enumerate(low))) % p
                   for x in range(p))  # no root suffices in degrees 2 and 3
        basis = p**np.arange(k)
        digits = self.t[:, None] // basis % p
        self.add = (((digits[:, None] + digits[None, :]) % p) @ basis).astype(np.int32)
        self.neg = ((-digits % p) @ basis).astype(np.int32)
        conv = np.zeros((2*k-1, q, q), dtype=np.int32)
        for i, j in itertools.product(range(k), repeat=2):
            conv[i+j] += digits[:, i, None] * digits[None, :, j]
        for n in range(2*k-2, k-1, -1):
            for j, c in enumerate(low):
                conv[n-k+j] -= c * conv[n]
        self.mul = np.einsum('i,ijk->jk', basis, conv[:k] % p).astype(np.int32)
        assert np.all(np.sort(self.mul[1:], axis=1) == self.t)
        assert np.array_equal(self.power(q), self.t)

    def power(self, n):
        value = np.ones(self.q, dtype=np.int32)
        for _ in range(n):
            value = self.mul[value, self.t]
        return value


def families(f):
    p, t, add, mul = f.p, f.t, f.add, f.mul
    theta = p
    powers = {e: f.power(e) for e in (0, 1, 2, 3, p, p+1, p+2, 2*p, 3*p, p*p)}
    one, square, cube, frob = (powers[e] for e in (0, 2, 3, p))
    flat = np.zeros_like(t)
    dt2, dt3 = mul[2, t], mul[3, square]

    def curve(x, y, z, dx, dy, dz):
        return np.stack((x, y, z), axis=1), np.stack((dx, dy, dz), axis=1)

    moment = curve(t, square, cube, one, dt2, dt3)
    yield 'moment', [moment]
    yield 'hermitian', [curve(t, square, powers[p+1], one, dt2, frob)]
    def bch(x, dx):
        return curve(x, powers[p+1], powers[p+2], dx, frob, mul[2, powers[p+1]])
    yield 'bch', [bch(t, one)]
    yield 'shear', [curve(t, add[square, mul[theta, frob]],
                          add[cube, mul[theta, powers[p+1]]],
                          one, dt2, add[dt3, mul[theta, frob]])]
    for alpha in (1, 2):
        x = add[frob, mul[p-alpha, t]]
        dx = mul[p-alpha, one]
        yield f'as{alpha}_23', [curve(x, square, cube, dx, dt2, dt3)]
        yield f'as{alpha}_bch', [bch(x, dx)]
    yield 'lin_all', [curve(add[t, frob], add[square, powers[2*p]],
                            add[cube, powers[3*p]], one, dt2, dt3)]
    # Dickson D_n(t,1) and its formal derivative by the same recurrence.
    prev, cur, dprev, dcur = mul[2, one], t, flat, one
    for _ in range(2, p+3):
        new = add[mul[t, cur], f.neg[prev]]
        dnew = add[add[cur, mul[t, dcur]], f.neg[dprev]]
        prev, cur, dprev, dcur = cur, new, dcur, dnew
    yield 'dickson', [curve(t, square, cur, one, dt2, dcur)]
    # Divide the formal tangent by its common factor t in components 2 and 3.
    twist = curve(frob, mul[theta, square], cube,
                  flat, mul[mul[2, theta], one], mul[3, t])
    twist2 = curve(mul[2, powers[p*p]], square, mul[theta, cube],
                   flat, mul[2, one], mul[mul[3, theta], t])
    yield 'twist_union', [moment, twist, twist2]
    wild = curve(t, powers[2*p], powers[3*p], one, flat, flat)
    yield 'wild_cycle', [(np.roll(wild[0], j, axis=1), np.roll(wild[1], j, axis=1))
                         for j in range(3)]
    for size in (3, 5):
        weights = [add[1, mul[j, theta]] for j in range(size)]
        yield f'weights{size}', [(mul[w, moment[0]], mul[w, moment[1]]) for w in weights]
        if size == 5:
            yield 'wild_weights5', [
                curve(mul[w, t], mul[frob[w], powers[2*p]], mul[frob[w], powers[3*p]],
                      mul[w, one], flat, flat) for w in weights]


def ordered_counts(f, points):
    q = f.q
    pairs_j, pairs_k = np.triu_indices(len(points))
    pair_sum = f.add[points[pairs_j], points[pairs_k]]
    counts = np.zeros(q**3, dtype=np.int32)
    for i, pt in enumerate(points):
        start = pairs_j.searchsorted(i)
        j, k = pairs_j[start:], pairs_k[start:]
        sums = f.add[pair_sum[start:], pt]
        labels = (sums[:, 0]*q+sums[:, 1])*q+sums[:, 2]
        mult = np.where((i < j) & (j < k), 6, np.where(i == k, 1, 3))
        np.add.at(counts, labels, mult)
    assert counts.sum(dtype=np.int64) == len(points)**3
    return counts


def plane_max(f, points):
    q = f.q
    # Normalize first nonzero coefficient to 1. Histogram all offsets.
    normals = [(1, b, c) for b in range(q) for c in range(q)]
    normals.extend((0, 1, c) for c in range(q))
    normals.append((0, 0, 1))
    best = 0
    for i in range(0, len(normals), 128):
        ns = np.array(normals[i:i+128], dtype=np.int32)
        x, y, z = (f.mul[ns[:, j, None], points[:, j]] for j in range(3))
        values = f.add[f.add[x, y], z]
        labels = values + q*np.arange(len(ns))[:, None]
        best = max(best, np.bincount(labels.ravel()).max())
    return best


def singular(f, tangents):
    # det(A,B,C) = (A x B).C. Parameters are ordered and labelled.
    a, b, c = tangents
    def minor(i, j):
        return f.add[f.mul[a[:, i, None], b[:, j]],
                     f.neg[f.mul[a[:, j, None], b[:, i]]]]
    cross = np.stack([minor(1, 2), minor(2, 0), minor(0, 1)], axis=-1)
    total = 0
    for row in cross:
        x, y, z = (f.mul[row[:, j, None], c[:, j]] for j in range(3))
        total += np.count_nonzero(f.add[f.add[x, y], z] == 0)
    return total


def independent_checks(f, pts, counts):
    # Spot-check complete ordered fibres directly by iterating the first two slots.
    lookup = set(map(tuple, pts))
    for idx in dict.fromkeys([0, len(counts)-1, int(counts.argmax()), int(counts.argmin())]):
        target = np.array(np.unravel_index(idx, (f.q,)*3))
        third = f.add[target, f.neg[f.add[pts[:, None, :], pts]]]
        assert sum(tuple(row) in lookup for row in third.reshape(-1, 3)) == counts[idx]


def coloured_counts(f, components):
    first, second, third = (comp[0] for comp in components[:3])
    pairs = f.add[second[:, None], third]
    hist = np.zeros(f.q**3, dtype=np.int32)
    for pt in first:
        sums = f.add[pt, pairs]
        idx = (sums[:, :, 0]*f.q+sums[:, :, 1])*f.q+sums[:, :, 2]
        np.add.at(hist, idx.ravel(), 1)
    assert hist.sum() == f.q**3
    return hist.max(), np.count_nonzero(hist == 0)


def verify_weight_slices(f, counts):
    # A component with weight w is (x, x^2/w, x^3/w^2).
    # Scaling the first coordinate reduces coverage to x_total = 0 and 1.
    weights = [f.add[1, f.mul[j, f.p]] for j in range(5)]
    square, cube = f.power(2), f.power(3)
    ys, zs = [], []
    for w in weights:
        inv = np.flatnonzero(f.mul[w] == 1).item()
        ys.append(f.mul[inv, square])
        zs.append(f.mul[f.mul[inv, inv], cube])
    u, v = f.t[:, None], f.t[None, :]
    for target in (0, 1):
        z = f.add[target, f.neg[f.add[u, v]]]
        hist = np.zeros(f.q**2, dtype=np.int32)
        for i, j, k in itertools.product(range(5), repeat=3):
            sy = f.add[f.add[ys[i][u], ys[j][v]], ys[k][z]]
            sz = f.add[f.add[zs[i][u], zs[j][v]], zs[k][z]]
            # Only the first colour owns the common origin.
            mask = ((i == 0) | (u != 0)) & ((j == 0) | (v != 0)) & ((k == 0) | (z != 0))
            hist += np.bincount((f.q*sy + sz)[mask], minlength=f.q**2).astype(np.int32)
        assert np.array_equal(hist, counts.reshape(f.q, -1)[target])


def fields(q):
    f = Field(q)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['q','family','size','max_R3','max_plane','holes','jac_zero',
                     'coloured_max','coloured_holes','min_R3'])
    for name, components in families(f):
        pts = np.unique(np.concatenate([c[0] for c in components]), axis=0)
        counts = ordered_counts(f, pts)
        independent_checks(f, pts, counts)
        holes = np.count_nonzero(counts == 0)
        chosen = [c[1] for c in components[:3]]
        jac = singular(f, chosen if len(chosen) == 3 else chosen*3)
        plane = plane_max(f, pts)
        if name == 'moment':
            assert (holes, counts.max(), plane, jac) == (
                q**3-math.comb(q+2, 3), 6, 3, 3*q*q-2*q)
        if name == 'hermitian':
            assert jac == q*q+f.p*q*(q-1)
        if name == 'weights5':
            verify_weight_slices(f, counts)
            weighted_counts = counts.copy()
        if name == 'wild_weights5':
            assert np.array_equal(np.sort(weighted_counts), np.sort(counts))
        colour = coloured_counts(f, components) if len(components) >= 3 else ('', '')
        writer.writerow([q, name, len(pts), counts.max(), plane, holes, jac, *colour, counts.min()])
        sys.stdout.flush()


def carry():
    for p, m in itertools.product((5, 7), (2, 3, 4)):
        mod = p**m
        places = [p**i for i in range(1, m)]
        corrections = [(-sum(c*x for c, x in zip(ds, places))) % mod
                       for ds in itertools.product(range(3), repeat=m-1)]
        assert len(set(corrections)) == 3**(m-1)
        label = (mod-1)//2
        pts = [(label+c) % mod for c in corrections]
        target = (3*label-3*sum(places)) % mod
        counts = Counter(map(sum, itertools.product(pts, repeat=3)))
        fibre = [counts[target+j*mod] for j in range(3)]
        assert sum(fibre) >= 7**(m-1)
        print(p, m, len(pts), target, fibre, sum(fibre))
    # Every possible raw digit sum of three labels in a three-digit cyclic row.
    for p in (5, 7):
        mod = p**3
        digits = np.arange(3*(p-1)+1)
        raw = np.stack(np.meshgrid(digits, digits, digits, indexing='ij'), axis=-1)
        places = np.array([1, p, p*p])
        integer = (raw @ places) % mod
        field_digits = raw % p
        field_label = field_digits @ places
        correction = (raw // p) @ (p*places)
        assert np.all((integer-correction) % mod == field_label)
        incoming = np.zeros_like(raw)
        for j in range(1, 3):
            incoming[..., j] = (raw[..., j-1] + incoming[..., j-1]) // p
        assert incoming.max() == 2
        assert np.all((field_digits + incoming) % p == integer[..., None] // places % p)
        transitions = np.unique(field_label * mod + integer)
        max_outputs = np.bincount(transitions // mod).max()
        assert max_outputs == 9
        print(f'p={p}: {integer.size} raw digit triples, max cyclic targets per field target {max_outputs}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['25','49','125','carry'])
    arg = parser.parse_args().case
    if arg == 'carry':
        carry()
    else:
        fields(int(arg))
