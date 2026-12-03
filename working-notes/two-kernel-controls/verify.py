"""Exact checks for calculation.md. Run with python3 -B verify.py (standard library)."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def output(word):
    return [a + 2*b + c for a, b, c in zip(word, word[1:], word[2:])]


def pair_weight(x, y):
    return (x + y - F(13, 3))**2 + 2*(x - y)**2


def check_pair_certificate():
    potentials = dict(zip(
        "001 002 010 011 012 020 100 101 102 110 111 200 201 202 210".split(),
        (0, 0, 37, 76, 169, 100, 74, 41, 62, 120, 161, 200, 185, 224, 0),
    ))
    slacks = []
    for word in product(range(3), repeat=4):
        x, y = output(word)
        if 1 <= min(x, y) and max(x, y) <= 4:
            key = "".join(map(str, word))
            cost = 9*pair_weight(x, y) - 126*word[0] + 3
            slacks.append(potentials[key[1:]] - potentials[key[:-1]] - cost)
    assert (len(slacks), min(slacks), max(slacks)) == (32, 0, 229)
    plus, minus = (1, 3, 3, 1), (1, 1, -1, -1)
    b = sum(x*x for x in plus) + 2*sum(x*x for x in minus)
    ell = sum(plus)**2 + 2*sum(minus)**2
    a = F(3384, 3125)
    assert (b, ell) == (28, 64) and F(1, 2)*ell >= a*b
    print("Two outputs, cap 4: 32 edges, integer slacks 0..229; gap >= 1/3.")

    # Shift-invariant one-coordinate comparison, using uniform phases on each cycle.
    law = Counter()
    for period, mass in [((1,), F(1, 3)), ((0, 0, 1), F(2, 3))]:
        for i in range(len(period)):
            v = tuple(period[(i+j) % len(period)] for j in range(4))
            law[(v[0], *output(v))] += mass/len(period)
    e = sum(p*v for (v, x, y), p in law.items())
    var_x = sum(p*(x-4*e)**2 for (v, x, y), p in law.items())
    q = sum(p*pair_weight(x, y) for (v, x, y), p in law.items())
    assert e == F(5, 9) and var_x - 3*e == F(5, 81)
    assert q <= 14*e-F(1, 3)
    print("Scalar comparison at the elementary variance floor: surplus", var_x-3*e)


# Multiplicity, two equiprobable blocks. Select the row with mass proportional to k*length.
BLOCKS = [(76, "00211", "12001"), (32, "01001", "20210"),
          (160, "001001", "120211"), (141, "001021", "021001"),
          (48, "001021", "112001")]


def pair_law_and_spectrum():
    length_mass = sum(k*len(a) for k, a, b in BLOCKS)
    ac = [0]*max(len(a) for k, a, b in BLOCKS)
    total = 0
    pair_law = Counter()
    for k, first, second in BLOCKS:
        a, b = tuple(map(int, first)), tuple(map(int, second))
        assert len(a) == len(b) and len(a) >= 3
        total += k*(sum(a) + sum(b))
        diff = [x-y for x, y in zip(a, b)]
        for h in range(len(diff)):
            ac[h] += k*sum(x*y for x, y in zip(diff, diff[h:]))
        for p, q in product((a, b), repeat=2):
            values = output(p+q)
            assert min(values) >= 1 and max(values) <= 5
            for x, y in zip(values[:len(p)], values[1:len(p)+1]):
                pair_law[(x, y)] += F(k, 4*length_mass)
    assert (length_mass, ac) == (2634, [4336, 0, 0, 0, 0, 0])
    e = F(total, 2*length_mass)
    density = F(ac[0], 4*length_mass)
    assert e == F(958, 1317) and density/e == F(271, 479)
    assert 2*density/e > F(10958, 10000)
    assert sum(pair_law.values()) == 1 and pair_law[(5, 5)] == F(136, 1317)
    assert sum(p*x for (x, y), p in pair_law.items()) == 4*e
    print("Cap 5 blocks: 20 joins; mean V =", e, "; white variance / mean =", density/e)
    return pair_law


def gram(law, dim, level):
    # E[(level-X-Y) phi phi^T], with positive probabilities on the support.
    matrix = [[F(0) for j in range(dim)] for i in range(dim)]
    for (x, y), p in law.items():
        features = [1, x, y, x*y][:dim]
        for i in range(dim):
            for j in range(dim):
                matrix[i][j] += p*(level-x-y)*features[i]*features[j]
    return matrix


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in m[1:]])
               for j, x in enumerate(m[0]))


def certify_ratio(law, dim, lower, upper):
    lo, hi = F(lower), F(upper)
    assert det(gram(law, dim, lo)) < 0
    m = gram(law, dim, hi)
    for size in range(1, dim+1):
        assert det([row[:size] for row in m[:size]]) > 0
    print("  basis dimension", dim, ": quotient supremum in", (lower, upper))


def check_rayleigh(structured):
    marginal = {1: F(2, 3), 4: F(1, 3)}
    iid = {(x, y): p*q for x, p in marginal.items() for y, q in marginal.items()}
    q0 = sum(p*pair_weight(x, y) for (x, y), p in iid.items())
    assert q0 == F(109, 9)
    assert sum(p*(2*x-4)*(2*y-4) for (x, y), p in iid.items()) == 0
    assert sum(p*(2*x-4)**2 for (x, y), p in iid.items()) == 8
    print("Two-point-factor coefficient model:")
    for dim, lower, upper in [(2,"8.540","8.541"), (3,"8.849","8.850"), (4,"9.348","9.349")]:
        certify_ratio(structured, dim, lower, upper)
    print("Independent endpoint model:")
    # For weights depending only on x, E[(x+y)|x]=x+2 <= 6.
    # For tensor weights the target x+y <= 8; each bound is attained.
    for target, weight in [(6,lambda x,y: x-1), (8,lambda x,y: (x-1)*(y-1))]:
        denominator = sum(p*weight(x,y)**2 for (x,y),p in iid.items())
        numerator = sum(p*(x+y)*weight(x,y)**2 for (x,y),p in iid.items())
        assert denominator > 0 and numerator == target*denominator
    certify_ratio(iid, 3, "6.561", "6.562")
    print("  scalar and tensor suprema: 6 and 8; pair certificate has mean", q0)


def check_rank_example():
    b = {3*i for i in range(50)}
    c = {3*i+1+i%2 for i in range(50)}

    def ordered(left, right, n):
        return sum(n-i in right for i in left)

    actual = ordered(b|c, b|c, 4)
    shifted = sum(k*ordered(b, b, 4-t) for t,k in enumerate((1,2,1)))
    assert (actual, shifted) == (2, 4)
    for j in range(16):
        n = 6*j + 4
        assert ordered(b|c, b|c, n) == 3*j + 2
        assert sum(k*ordered(b, b, n-t) for t,k in enumerate((1,2,1))) == 4*j + 4
    print("Varying rank displacement: actual and constant-shift prediction at 4:", actual, shifted)


if __name__ == "__main__":
    check_pair_certificate()
    check_rayleigh(pair_law_and_spectrum())
    check_rank_example()
