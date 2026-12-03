"""Enumerate a Singer plane and the two factors using only finite-field operations."""
import argparse
import json
import random
from array import array
from collections import Counter
from itertools import product


def prime_factors(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            result.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        result.append(n)
    return result


class Field:
    def __init__(self, p, d):
        q = p ** d
        self.q = q
        digits = [tuple((i // p ** j) % p for j in range(d)) for i in range(q)]
        encode = lambda v: sum(x * p ** i for i, x in enumerate(v))
        self.add = [array("I", (encode((x + y) % p for x, y in zip(a, b))
                                  for b in digits)) for a in digits]
        if d == 1:
            self.mul = [array("I", ((x * y) % p for y in range(q))) for x in range(q)]
        else:
            # Select a monic polynomial for which T generates the multiplicative group.
            for coeff in digits[1:]:
                seq, seen, val = [], set(), 1
                while val not in seen and val:
                    seen.add(val)
                    seq.append(val)
                    v = digits[val]
                    val = encode(((v[j-1] if j else 0) - v[-1]*coeff[j]) % p
                                 for j in range(d))
                if len(seq) == q - 1 and val == 1:
                    break
            else:
                raise ArithmeticError("no primitive polynomial found")
            log = {x: i for i, x in enumerate(seq)}
            self.mul = [array("I", (seq[(log[x] + log[y]) % (q-1)] if x and y else 0
                                    for y in range(q))) for x in range(q)]
        self.inv = [0] + [next(y for y in range(1, q) if self.mul[x][y] == 1)
                          for x in range(1, q)]

    def plus3(self, x, y, z):
        return self.add[self.add[x][y]][z]

    def power(self, x, n):
        ans = 1
        while n:
            if n % 2:
                ans = self.mul[ans][x]
            x = self.mul[x][x]
            n //= 2
        return ans

    def project(self, v):
        lead = next((x for x in v if x), 0)
        if not lead:
            return None
        row = self.mul[self.inv[lead]]
        return tuple(row[x] for x in v)


def singer_orbit(f, seed):
    q = f.q
    m = q*q + q + 1
    rng = random.Random(seed)
    mul, add = f.mul, f.add
    while True:
        a, b, c = rng.randrange(1, q), rng.randrange(q), rng.randrange(q)
        # Multiplication by T modulo T^3 = a + b*T + c*T^2.
        if any(f.power(x, 3) == f.plus3(a, mul[b][x], mul[c][mul[x][x]])
               for x in range(q)):
            continue
        i, j, k = 1, 0, 0
        point_log = {}
        for t in range(m):
            v = f.project((i, j, k))
            if v in point_log:
                break
            point_log[v] = t
            i, j, k = mul[a][k], add[i][mul[b][k]], add[j][mul[c][k]]
        if len(point_log) == m:
            assert f.project((i, j, k)) == (1, 0, 0)
            return point_log, (a, b, c)


def mat_apply(f, mat, v):
    return tuple(f.plus3(*(f.mul[x][y] for x, y in zip(row, v))) for row in mat)


def convol(a, b, m):
    counts = array("I", [0]) * m
    for x in a:
        for y in b:
            counts[(x+y) % m] += 1
    return counts


def max_window(points, length, m):
    s = sorted(points)
    s = s + [t+m for t in s]
    j = best = 0
    for i in range(len(points)):
        while j < len(s) and s[j] < s[i] + length:
            j += 1
        best = max(best, j-i)
    return best


def check(p, d, seed):
    q = p ** d
    m = q*q + q + 1
    f = Field(p, d)
    point_log, cubic = singer_orbit(f, seed)
    line = {(-point_log[v]) % m for v in point_log if v[2] == 0}
    raw = {f.project((x, f.power(x, p), f.add[f.power(x, p*p)][t]))
           for x in range(q) for t in range(p) if x or t}
    assert len(raw) == (p*q-1)//(p-1)
    rng = random.Random(seed+1)
    while True:
        mat = tuple(tuple(rng.randrange(q) for _ in range(3)) for _ in range(3))
        # Check that all projective points have a nonzero image.
        if all(any(mat_apply(f, mat, v)) for v in point_log):
            break
    block = {point_log[f.project(mat_apply(f, mat, v))] for v in raw}
    uu, uv, vv = convol(line, line, m), convol(line, block, m), convol(block, block, m)
    assert len(line) == q+1 and len(block) == len(raw)
    assert max(uu) == 2 and min(uv) >= 1 and max(uv) <= p*p+p+1
    assert all((v-1) % p == 0 for v in uv)
    assert sum(uv) == len(line)*len(block)
    return dict(p=p, d=d, q=q, M=m, seed=seed, cubic=cubic, matrix=mat,
                sizes=[len(line), len(block)], self_peaks=[max(uu), max(vv)],
                mixed_hist=dict(sorted(Counter(uv).items())),
                q_window=[max_window(line,q,m),max_window(block,q,m)])


if __name__ == "__main__":
    arg = argparse.ArgumentParser()
    arg.add_argument("--p", type=int)
    arg.add_argument("--d", type=int)
    arg.add_argument("--seed", type=int, default=301130)
    args = arg.parse_args()
    cases = [(args.p,args.d)] if args.p else [(2,3),(2,5),(2,7),(3,3),(3,4),(5,3),(7,2)]
    for p, d in cases:
        print(json.dumps(check(p, d, args.seed)), flush=True)
