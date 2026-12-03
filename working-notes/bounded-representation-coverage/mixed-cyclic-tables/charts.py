"""Check pointed cyclic differences, their projective involutions, and triple products."""
from collections import Counter
from itertools import permutations, product


def factors(n):
    return [r for r in range(2, n + 1) if n % r == 0 and all(r % i for i in range(2, int(r**0.5) + 1))]


class Field:
    """Tiny polynomial-basis extension; coordinates packed as base-p digits."""
    def __init__(self, p, degree):
        self.p = p
        self.degree = degree
        self.order = p**degree
        self.modulus = next(coef for coef in product(range(p), repeat=degree)
                            if all((r**degree + sum(a*r**i for i, a in enumerate(coef))) % p
                                   for r in range(p)))
        self.exps = self.power_table()

    def digits(self, n):
        return [(n // self.p**i) % self.p for i in range(self.degree)]

    def raw_mul(self, a, b):
        coeff = [0] * (2*self.degree - 1)
        for i, x in enumerate(self.digits(a)):
            for j, y in enumerate(self.digits(b)):
                coeff[i+j] += x*y
        for i in reversed(range(self.degree, len(coeff))):
            for j, v in enumerate(self.modulus):
                coeff[i-self.degree+j] -= v*coeff[i]
        return sum((v % self.p)*self.p**i for i, v in enumerate(coeff[:self.degree]))

    def power_table(self):
        order = self.order - 1
        for generator in range(2, self.order):
            exps = [1]
            value = generator
            while value != 1:
                exps.append(value)
                value = self.raw_mul(value, generator)
            if len(exps) == order:
                self.logs = {x:i for i, x in enumerate(exps)}
                return exps
        raise ValueError('extension has no primitive element')

    def mul(self, a, b):
        return self.exps[(self.logs[a] + self.logs[b]) % len(self.exps)] if a and b else 0


def table(p, kind):
    if kind == 'Ruzsa':
        m = p*(p-1)
        g = next(a for a in range(2, p) if all(pow(a, (p-1)//r, p) != 1 for r in factors(p-1)))
        positions = {n % p:n for n in range(m) if pow(g, n, p) == n % p}

        def matrix(x, shift):
            u, b = pow(g, shift, p), shift % p
            return (u*x, -u*x*(b+x), 1, -u*x)
    else:
        degree = 2 if kind == 'Bose' else 3
        field = Field(p, degree)
        theta = p
        order = field.order - 1
        m = order if degree == 2 else order // (p-1)
        vectors = {x:theta+x for x in range(p)}
        if degree == 3:
            vectors[p] = 1  # point at infinity on the projective line
        positions = {x:field.logs[a] % m for x, a in vectors.items()}
        theta_sq = field.mul(theta, theta)

        def matrix(x, shift):
            k = field.mul(field.exps[shift], vectors[x])
            kinv = field.exps[-field.logs[k] % order]
            def coefficient(v):
                return field.digits(field.mul(v, kinv))[degree-1]
            a, b, c = coefficient(1), coefficient(theta), coefficient(theta_sq)
            if degree == 2:
                c -= 1
            # Clear the norm to obtain quadratic polynomial coordinates in x.
            norm = field.exps[(field.logs[k] * (order // (p-1))) % order]
            assert 0 < norm < p
            return tuple(norm*v for v in (-b, -c, a, b))
    return m, positions, matrix


def normalize(p, values):
    unit = next((v % p for v in values if v % p), 0)
    return tuple(v*pow(unit, -1, p) % p for v in values) if unit else None


def multiply(p, x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % p, (a*f+b*h) % p, (c*e+d*g) % p, (c*f+d*h) % p)


def transform(p, mat, y):
    a, b, c, d = mat
    n, r = (a, c) if y == p else (a*y+b, c*y+d)
    if r % p:
        return n * pow(r, -1, p) % p
    return p if n % p else None


def regular_words(p, params, matrix, shift):
    # On the finite chart, the chosen homogeneous coordinates are quadratics.
    a, b, c = (matrix(i, shift) for i in (1, 2, 3))
    quadratic = [(cc-2*bb+aa)*pow(2,-1,p) % p for aa, bb, cc in zip(a,b,c)]
    linear = [(bb-aa-3*q) % p for aa, bb, q in zip(a,b,quadratic)]
    coords, deriv = {}, {}
    for x in params:
        if x == p:
            continue
        coords[x] = tuple(v % p for v in matrix(x, shift))
        assert all((q*(x*x-1)+l*(x-1)+aa-v) % p == 0
                   for q,l,aa,v in zip(quadratic,linear,a,coords[x]))
        deriv[x] = tuple((2*q*x+l) % p for q,l in zip(quadratic,linear))
    signed = [(perm, (-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)))
              for perm in permutations(range(4))]
    regular = Counter()
    for x,y,z in product(coords,repeat=3):
        xy = multiply(p,coords[x],coords[y])
        yz = multiply(p,coords[y],coords[z])
        word = multiply(p,xy,coords[z])
        rows = (word, multiply(p,deriv[x],yz),
                multiply(p,multiply(p,coords[x],deriv[y]),coords[z]), multiply(p,xy,deriv[z]))
        determinant = sum(sign*rows[0][i]*rows[1][j]*rows[2][k]*rows[3][l]
                          for (i,j,k,l), sign in signed)
        if determinant % p:
            regular[normalize(p,word)] += 1
    assert regular and max(regular.values()) <= 6**3
    return sum(regular.values()), max(regular.values())


def verify(p, kind):
    m, positions, matrix = table(p, kind)
    endpoints = {(a-b) % m:x for x, a in positions.items() for y, b in positions.items() if x != y}
    s = len(positions)
    assert len(endpoints) == s*(s-1) and 0 not in endpoints
    checked = 0
    max_singular = 0
    for shift in range(1, m):
        matrices = {}
        singular = 0
        for x, a in positions.items():
            mat = matrix(x, shift)
            v, w, r, z = mat
            if (v*z-w*r) % p == 0:
                singular += 1
                continue
            mat = normalize(p, mat)
            assert mat not in matrices.values()
            matrices[x] = mat
            assert normalize(p, multiply(p, mat, mat)) == (1,0,0,1)
            for y, b in positions.items():
                actual = endpoints.get((shift+a-b) % m)
                predicted = transform(p, mat, y)
                if predicted not in positions:
                    predicted = None
                # Ruzsa may have the zero field right endpoint (u*x/y never zero).
                if actual is None and (shift+a-b) % m == 0:
                    continue
                assert actual == predicted, (kind, p, shift, x, y, actual, predicted)
                checked += 1
        max_singular = max(max_singular, singular)
        assert singular <= 4
        if shift in {1, m//2, m-1} and p == 11:
            words = Counter(normalize(p, multiply(p, multiply(p, a, b), c))
                            for a, b, c in product(matrices.values(), repeat=3))
            print('Jacobian regular triples, max regular fibre', *regular_words(p,matrices,matrix,shift))
            print('words', kind, p, shift, 'inputs', sum(words.values()),
                  'images', len(words), 'max-fibre incl. singular Jacobians', max(words.values()))
    print('charts', kind, p, 'q', m-1, 'regular endpoint checks', checked, 'max singular indices', max_singular)


if __name__ == '__main__':
    for prime in (5,7,11,13):
        for name in ('Ruzsa','Bose','Singer'):
            verify(prime, name)
