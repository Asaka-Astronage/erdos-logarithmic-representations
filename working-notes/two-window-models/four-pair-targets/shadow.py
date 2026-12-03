"""Check the Singer product and its integer lifts. Python standard library."""
from array import array
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def singer(p):
    """Use the projective line spanned by 1 and T, in a cubic prime-field extension."""
    m = p*p + p + 1
    a, b = next((a, b) for a in range(p) for b in range(1, p)
                if all((x**3 + a*x + b) % p for x in range(p)))

    def multiply(x, y):
        c = [0]*5
        for i in range(3):
            for j in range(3):
                c[i+j] += x[i]*y[j]
        for i in (4, 3):
            c[i-2] -= a*c[i]
            c[i-3] -= b*c[i]
        return tuple(t % p for t in c[:3])

    for alpha in product(range(p), repeat=3):
        if alpha[1:] == (0, 0):
            continue
        value = (1, 0, 0)
        line = []
        for i in range(m):
            if value[2] == 0:
                line.append(i)
            value = multiply(value, alpha)
            if value[1:] == (0, 0):
                break
        if i + 1 == m:
            break
    assert len(line) == p+1
    assert len({(a-b) % m for a in line for b in line if a != b}) == m-1
    assert max(Counter((2*a-b) % m for a in line for b in line).values()) <= 2
    sums = {(a+b) % m for a, b in combinations(line, 2)}
    degrees = [sum((x+b) % m in sums for b in line) for x in range(m)]
    assert min(degrees) >= (len(line)-2)/2
    return m, line, degrees


def run(primes, seed):
    digits = [singer(p) for p in primes]
    moduli = [d[0] for d in digits]
    modulus = prod(moduli)
    basis = [(modulus//m)*pow(modulus//m, -1, m) for m in moduli]
    residues = sorted(sum(x*c for x, c in zip(word, basis)) % modulus
                      for word in product(*(d[1] for d in digits)))
    length = 2*modulus
    rng = Random(seed)
    high = sorted(length + r + rng.randrange(4)*modulus for r in residues)
    histogram = bytearray(6*length)
    for a, b in combinations(high, 2):
        histogram[a+b] += 1
    assert max(histogram) <= 4
    hot = [f for f in range(2*length, 4*length) if histogram[f] == 4]
    modular_hot = prod(p*(p+1)//2 for p in primes)
    sum_residues = prod((p+1)*(p+2)//2 for p in primes)
    degree = array('H', [0]) * (2*length)
    for f in hot:
        for y in high:
            x = f - y
            if 0 <= x < len(degree):
                degree[x] += 1
    # Exclude points of the same residue as an existing point.
    outside = bytearray([1])*modulus
    for r in residues:
        outside[r] = 0
    stats = Counter(degree[x] for x in range(len(degree)) if outside[x % modulus])
    print('primes', primes, 'seed', seed, 'M', modulus, 'L', length, 'Y', len(high),
          'modular_hot', modular_hot, 'modular_sum_support', sum_residues,
          'integer_hot', len(hot), 'outside_x', sum(stats.values()),
          'blocked', sum(stats.values())-stats[0], 'min_max', (min(stats), max(stats)))
    if hot:
        f, y = next((f, y) for f in hot for y in high
                    if 0 <= f-y < 2*length and outside[(f-y) % modulus])
        high_set = set(high)
        pairs = [(a, f-a) for a in high if a < f-a and f-a in high_set]
        assert len(pairs) == 4 and f-y not in high_set
        print('example', 'f', f, 'x', f-y, 'y', y, 'four', pairs)
    if primes == (3, 5, 7):
        mod_counts = Counter((a+b) % modulus for a, b in combinations(residues, 2))
        assert max(mod_counts.values()) == 4
        assert sum(v == 4 for v in mod_counts.values()) == modular_hot
        assert len({(a+b) % modulus for a,b in combinations_with_replacement(residues,2)}) == sum_residues
        # Independent validation of every outside point against the hot set.
        hot_set = set(hot)
        for x in range(2*length):
            if outside[x % modulus]:
                assert sum(x+y in hot_set for y in high) == degree[x]


if __name__ == '__main__':
    for params in ((3, 5, 7), (5, 11, 17), (7, 17, 23)):
        run(params, 20261203)
