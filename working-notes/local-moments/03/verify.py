"""Independent checks of support, all shared moments, and the signed-square rows."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from matching_law import Branch, affine_law, cyclic_law, integer_law, profile
from parity_certificate import constant, dyadic_targets, guaranteed_size


def orders(A, n, modulus=None):
    if modulus is None:
        return sum(x+y == n for x in A for y in A)
    return sum((x+y) % modulus == n for x in A for y in A)


def orbit_atoms(p, branch):
    """Direct pushforward to every actual atom for small cases."""
    nodes, probs = affine_law(p, branch)
    wins = [(None, 1-sum(q for _, _, q in branch.edges))]
    wins.extend(((i, j), q) for i, j, q in branch.edges)
    law = defaultdict(F)
    for signs in product((-1, 1), repeat=len(nodes)):
        sign_mass = F(1)
        for a, s in zip(nodes, signs):
            sign_mass *= (1+s*a)/2
        singles = {i: u+sum(c*(s-a) for c, s, a in zip(v, signs, nodes))
                   for i, (u, v) in probs.items()}
        for win, mass in wins:
            if not mass:
                continue
            atoms = {frozenset([0, *(i for i, v in branch.fixed.items() if v)]): mass*sign_mass}
            for i, j, _ in branch.edges:
                options = [((i, j), F(1))] if win == (i, j) else [
                    ((), 1-singles[i]-singles[j]), ((i,), singles[i]), ((j,), singles[j])]
                nxt = defaultdict(F)
                for A, prob in atoms.items():
                    for add, w in options:
                        assert w >= 0
                        if w:
                            nxt[A.union(add)] += prob*w
                atoms = nxt
            for A, w in atoms.items():
                law[A] += w
    return law


def direct_moments(p, laws, predicate):
    dist = defaultdict(F)
    for b in laws:
        for A, w in orbit_atoms(p, b).items():
            dist[A] += w*b.weight
    assert sum(dist.values()) == 1
    assert all(predicate(A) for A in dist)
    for i in range(1, len(p)):
        assert sum(w for A, w in dist.items() if i in A) == p[i]
        for j in range(1, i):
            assert sum(w for A, w in dist.items() if i in A and j in A) == p[i]*p[j]
    return len(dist)


def contract(p, branches, n, modulus=None, break_covariance=False):
    """Sum the factorized finite law onto every pair of output coordinates."""
    singles = defaultdict(F)
    pairs = defaultdict(F)
    assert sum(b.weight for b in branches) == 1
    for b in branches:
        assert b.weight > 0
        nodes, endpoints = affine_law(p, b)
        edge_of = {v: (i, j) for i, j, _ in b.edges for v in (i, j)}
        assert set(edge_of).isdisjoint(b.fixed)
        assert sorted([*edge_of, *b.fixed]) == list(range(1, len(p)))
        variances = [0 if break_covariance else 1-a*a for a in nodes]
        for i, j, _ in b.edges:
            assert orders({i, j}, n, modulus) == 2
            # All affine coefficients are nonnegative in the sorted-node realization.
            hi = F(0)
            for v in (i, j):
                u, vec = endpoints[v]
                assert min(vec, default=0) >= 0
                assert u-sum(c*(1+a) for c, a in zip(vec, nodes)) >= 0
                hi += u+sum(c*(1-a) for c, a in zip(vec, nodes))
            assert hi <= 1
        wins = {None: 1-sum(q for _, _, q in b.edges)}
        wins.update({(i, j): q for i, j, q in b.edges})
        for win, mass in wins.items():
            assert mass >= 0
            if mass:
                A = {0, *(i for i, v in b.fixed.items() if v), *(win or ())}
                r = orders(A, n, modulus)
                assert int(modulus is not None or n >= 37) <= r <= 3
        for i in range(1, len(p)):
            ei = edge_of.get(i)
            qi = wins[ei] if ei else 0
            ui, vi = endpoints[i] if ei else (b.fixed[i], [])
            singles[i] += b.weight*(qi+(1-qi)*ui)
            for j in range(1, i):
                ej = edge_of.get(j)
                qj = wins[ej] if ej else 0
                if ei is not None and ei == ej:
                    moment = qi
                else:
                    uj, vj = endpoints[j] if ej else (b.fixed[j], [])
                    cov = sum(x*y*v for x, y, v in zip(vi, vj, variances))
                    # Three disjoint winner cases, including fixed endpoints.
                    moment = qi*uj+qj*ui+(1-qi-qj)*(ui*uj+cov)
                pairs[j, i] += b.weight*moment
    return (all(singles[i] == p[i] for i in singles)
            and all(v == p[i]*p[j] for (i, j), v in pairs.items()))


def polynomial_profile(stop):
    # Build the numerator of P(z) over the single denominator sqrt(1-z^2).
    c = [F(1)]
    for i in range(1, stop+1):
        c.append(c[-1]*F(2*i-1, 2*i))
    h = [F(0)]*20
    h[0], h[2] = F(1), F(-1, 2)
    den = sum(c[:9])
    for j in range(1, 10):
        h[2*j] += c[j-1]/(2*den)
        h[2*j+1] += c[j-1]/den
    square = [F(0)]*39
    for i, a in enumerate(h):
        for j, b in enumerate(h):
            square[i+j] += a*b
    p = profile(stop)
    for n in range(stop+1):
        assert p[n] == sum(a*c[(n-j)//2] for j, a in enumerate(h) if j <= n and (n-j)%2 == 0)
        actual = sum(p[i]*p[n-i] for i in range(n+1))
        assert actual == sum(square[n%2:min(n+1, len(square)):2])
        assert 0 <= actual <= 2 and (n < 37 or actual == 2)
        if n:
            assert 0 <= p[n] <= F(3, 10)
    print('rational profile, direct convolution through', stop, 'and numerator checked')


def short_certificate():
    # Expand every row as a function on Boolean atoms independently of the geometric formula.
    M, N, h = 1, 8, 3
    t = F(h-1, h)
    blocks = [(s, range((s+1)//2, s+1)) for s in dyadic_targets(M, N)]
    high = sum(2*t**s for i in range(N+1) for j in range(i, N+1)
               if (s := i+j) > N and s%2 == 0)
    common = constant(M, N, h)
    for bits in product(range(2), repeat=N):
        A = {0, *(i for i, b in enumerate(bits, 1) if b)}
        U = [sum(i+j == s for i in A for j in A if i <= j) for s in range(N+1)]
        sqrow = high+2*sum((-t)**s*u for s, u in enumerate(U))-1
        sqrow -= sum(t**(2*s)*len(A.intersection(I)) for s, I in blocks)
        assert sqrow >= 0
        total = sqrow
        for s in range(1, N+1):
            row = 2*(-t)**s*(1-U[s])
            if s in dict(blocks):
                row += t**(2*s)*(len(A.intersection(dict(blocks)[s]))-1)
            if 1 <= orders(A, s) <= 2:
                assert row >= 0
            total += row
        assert total == common < 0
    A = {0, 1, 3, 5}
    assert all(1 <= orders(A, s) <= 2 for s in range(1, 6))
    assert all(constant(1, 5, h) >= 0 for h in range(2, 30))
    assert all(1 <= orders({0,1}, s, 3) <= 2 for s in range(3))
    print('K=2, all 256 masks and cancellation at N=8:', common, '; feasible N=5 and mod 3 controls')
    for m, n, h in [(2,356,33), (3,356,33), (4,5118,319), (5,5118,319), (6,25456,1321)]:
        c = constant(m, n, h)
        assert c < 0
        # Integer upper bound in units of one millionth.
        print('K=2 M,N,h', m, n, h, 'constant <=', -((-c.numerator*10**6)//c.denominator), '/ 1000000')
    for m in range(1, 101):
        n, h = guaranteed_size(m)
        b = n//h
        assert 6*n*n < 2**b and h & (h-1) == 0
        assert len(dyadic_targets(m,h//4-1)) == m+4
    print('compact size and tail inequalities, M=1..100')


def main():
    short_certificate()
    polynomial_profile(192)
    p = [F(1), F(1,4), F(1,5), F(1,6), F(1,7), F(1,8), F(1,9)]
    b = Branch(F(1), {}, [(1, 2, p[1]*p[2]), (3, 4, p[3]*p[4]), (5, 6, p[5]*p[6])])
    size = direct_moments(p, [b], lambda A: sum(i in A and j in A for i,j,_ in b.edges) <= 1)
    print('heterogeneous matching, actual atoms and all moments:', size)
    for n in (8, 10):
        p, b = integer_law(n)
        size = direct_moments(p, b, lambda A: orders(A, n) <= 3)
        print('integer scope', n, 'actual atoms', size)
    for n in (1,2,3,9,18,35,36,37,38,40,65,66):
        p, b = integer_law(n)
        assert contract(p, b, n)
        print('integer scope', n, 'all shared moments, exact finite sign law', flush=True)
    p, b = integer_law(37)
    assert not contract(p, b, 37, break_covariance=True)
    print('negative control: omitting latent sign variances breaks shared moments')
    for t in (4, 5):
        m = 2*(t*t-t+1)
        for n in range(m):
            p, b = cyclic_law(t,n)
            assert contract(p,b,n,modulus=m)
        print('cyclic full shared moments and support, all targets m=', m)
    from verify_prefix import old_face, verify
    verify('prefix66.json')
    old_face()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
