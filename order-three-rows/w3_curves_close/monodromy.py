"""Exact finite-field certificates for the projected color covers on rational lines."""
from itertools import combinations_with_replacement
import argparse
import os

os.environ["OMP_NUM_THREADS"] = "1"
P = 1009
COLORS = ((1, 4, 25, 0), (-6, 9, 0, 1), (15, 36, -9, 3))
X = 11
TYPES = list(combinations_with_replacement(range(6), 3))


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def derivative(f):
    return trim([i * f[i] % P for i in range(1, len(f))])


def remainder(f, g):
    f = f[:]
    inv = pow(g[-1], -1, P)
    while len(f) >= len(g):
        offset, a = len(f) - len(g), f[-1] * inv % P
        for i, b in enumerate(g):
            f[offset+i] = (f[offset+i] - a*b) % P
        trim(f)
    return f


def gcd(f, g):
    while g:
        f, g = g, remainder(f, g)
    return [a * pow(f[-1], -1, P) % P for a in f] if f else []


def quotient(f, g):
    f = f[:]
    h = [0] * (len(f)-len(g)+1)
    inv = pow(g[-1], -1, P)
    while len(f) >= len(g):
        i = len(f)-len(g)
        h[i] = f[-1]*inv % P
        for j, b in enumerate(g):
            f[i+j] = (f[i+j] - h[i]*b) % P
        trim(f)
    assert not f
    return h


def prod(f, g):
    h = [0] * (len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return trim([a % P for a in h])


def resultant(f, g):
    a = 1
    while len(g) > 1:
        m, n = len(f)-1, len(g)-1
        h = remainder(f, g)
        if not h:
            return 0
        a = a * (-1)**(m*n) * pow(g[-1], m-len(h)+1, P) % P
        f, g = g, h
    return a * pow(g[0], len(f)-1, P) % P if g else 0


def interpolate(values):
    # Newton expansion in binomial polynomials at consecutive integers.
    f, basis = [0]*len(values), [1]
    for j in range(len(values)):
        for i, b in enumerate(basis):
            f[i] = (f[i]+values[0]*b) % P
        values = [(b-a) % P for a, b in zip(values, values[1:])]
        basis = [c*pow(j+1, -1, P) % P for c in prod(basis, [-j, 1])]
    return trim(f)


def ppower(f, mod):
    h, b, e = [1], f, P
    while e:
        if e & 1:
            h = remainder(prod(h, b), mod)
        b = remainder(prod(b, b), mod)
        e //= 2
    return h


def factor_degrees(f):
    n = len(f)-1
    assert len(gcd(f, derivative(f))) == 1
    x, counts = [0, 1], {}
    for j in range(1, n+1):
        x = ppower(x, f)
        diff = x[:] + [0]*max(0, 2-len(x))
        diff[1] = (diff[1]-1) % P
        total = len(gcd(f, trim(diff)))-1
        counts[j] = (total-sum(i*v for i,v in counts.items() if j%i==0))//j
        if sum(i*v for i,v in counts.items()) == n:
            break
    return tuple(i for i,v in counts.items() for _ in range(v))


def form(triple, y, z):
    orig = [i for i in triple if i < 3]
    swap = [i-3 for i in triple if i >= 3]
    if len(orig) < len(swap):
        orig, swap, y, z = swap, orig, z, y
    if len(set(orig)) == 3:
        x = X * pow(27, -1, P) % P
        h = (810*x*x-y)*pow(324, -1, P) % P
        return [(h*(29160*x*x+4320*x+7-5832*h)) % P,
                (107163*x**3+22464*x*x+x+540*h-z) % P,
                (30618*x*x+4536*x-5) % P, (2916*x+216) % P]
    if swap:
        i, j = orig
        k, = swap
    else:
        i = j = next(i for i in orig if orig.count(i) >= 2)
        k = sum(orig)-2*i
    a,c,d,e = COLORS[i]
    b,C,D,E = COLORS[j]
    h,k3,k2,k1 = COLORS[k]
    degree = 9 if i != j else (4 if swap else 3)
    values = []
    for r in range(degree+1):
        s = X-r
        yr, zr = h*r*r, ((k3*r+k2)*r+k1)*r
        if swap:
            yr, zr = zr, yr
        if i == j:
            m2a = a*s*s+yr-y  # 2a times the product of the other two slots
            val = 2*a*(c*s**3+d*s*s+e*s+zr-z)-(3*c*s+2*d)*m2a
        else:
            A, B, F = a+b, -2*b*s, b*s*s+yr-y
            g3, g2 = c-C, 3*C*s+d+D
            g1, g0 = -3*C*s*s-2*D*s+e-E, C*s**3+D*s*s+E*s+zr-z
            L = g3*(B*B-A*F)-g2*A*B+g1*A*A
            H = g3*B*F-g2*A*F+g0*A*A
            val = A*H*H-B*H*L+F*L*L
        values.append(val % P)
    return interpolate(values)


def pair_test(triple, y, z):
    if len(set(triple)) != 2:
        return None
    i = next(i for i in triple if triple.count(i) == 2)
    k = sum(triple)-2*i
    a = COLORS[i % 3][0]
    h, c, d, e = COLORS[k % 3]
    swapped_pair = i >= 3
    cross = swapped_pair != (k >= 3)
    # a times the squared difference (t-w)^2 in the quadratic pair.
    y_pair = z if swapped_pair else y
    return trim([(2*y_pair-a*X*X) % P,
                 (2*a*X-(2*e if cross else 0)) % P,
                 (-a-2*(d if cross else h)) % P, (-2*c if cross else 0) % P])


def certificate(fixed_plane):
    triples = [t for t in TYPES if sum(i < 3 for i in t) >= 2] if fixed_plane else TYPES
    polys, degrees, witnesses = {}, {}, {}
    for t in triples:
        def at(s):
            return form(t, s, s if fixed_plane else 7*s+13)
        n = len(at(0))-1
        limit = 3*(2*n-2)
        vals, norms = [], []
        for s in range(max(limit, 3*n+9)+3):
            f = at(s)
            assert len(f) == n+1 and f[-1] == at(0)[-1]
            vals.append(resultant(f, derivative(f)))
            test = pair_test(t, s, s if fixed_plane else 7*s+13)
            if test is not None:
                norms.append(resultant(f, test))
        discriminant = interpolate(vals)
        assert 0 < len(discriminant)-1 <= limit
        polys[t], degrees[t] = discriminant, n
        if norms:
            norm = interpolate(norms)
            assert 0 < len(norm)-1 <= 3*n+9
            polys[("pair", t)] = norm
        irred = primitive = None
        for s in range(P):
            f = at(s)
            if len(gcd(f, derivative(f))) > 1:
                continue
            degs = factor_degrees(f)
            if degs == (n,) and irred is None:
                irred = s
            if n == 3 or (n == 4 and 3 in degs) or (n == 9 and (5 in degs or 7 in degs)):
                if primitive is None:
                    primitive = (s, degs)
            if irred is not None and primitive is not None:
                break
        assert irred is not None and primitive is not None, (t, irred, primitive)
        witnesses[t] = (irred, *primitive)
    print('colors degree disc_deg private_simple_deg irreducible_at primitive_at degrees_at_primitive')
    for t,f in polys.items():
        repeated = gcd(f, derivative(f))
        simple = quotient(f, repeated)
        simple = quotient(simple, gcd(simple, repeated))
        for u,h in polys.items():
            if u != t:
                simple = quotient(simple, gcd(simple, h))
        assert len(simple) > 1, t
        if t[0] == "pair":
            print("pair_" + "".join(map(str, t[1])), "-", len(f)-1, len(simple)-1, "-", "-", "-")
            continue
        i, j, pattern = witnesses[t]
        print(''.join(map(str,t)), degrees[t], len(f)-1, len(simple)-1, i, j, ','.join(map(str,pattern)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--fixed-plane', action='store_true')
    certificate(parser.parse_args().fixed_plane)
