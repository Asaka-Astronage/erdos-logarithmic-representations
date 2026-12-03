"""Find an exact law for a specific window with the round-3 product moments."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json
import sys
import warnings

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix

PREVIOUS = Path(__file__).resolve().parent.parent / "03"
sys.path.insert(0, str(PREVIOUS))
from matching_law import profile


def solve_mod_inverse(matrix, prime):
    size = len(matrix)
    aug = np.column_stack((matrix, np.eye(size, dtype=np.int64))) % prime
    for j in range(size):
        candidates = np.flatnonzero(aug[j:, j])
        if not candidates.size:
            return None
        k = j + candidates[0]
        aug[[j, k]] = aug[[k, j]]
        aug[j] = aug[j] * pow(int(aug[j, j]), -1, prime) % prime
        coefficients = aug[:, j].copy()
        coefficients[j] = 0
        aug[:, j:] = (aug[:, j:] - coefficients[:, None] * aug[j, j:]) % prime
    return aug[:, size:]


def rational_reconstruction(x, modulus):
    a, b, u, v = modulus, x, 0, 1
    while 2*b*b >= modulus:
        q, r = divmod(a, b)
        a, b, u, v = b, r, v, u-q*v
    if 2*v*v >= modulus or not v or gcd(b, v) != 1:
        return None
    return F(b, v)


def lift(matrix, rhs):
    indices = qr(matrix.T.astype(float), pivoting=True, mode="economic")[2][:matrix.shape[1]]
    square = matrix[indices].astype(np.int64)
    for prime in [65521, 65519, 65497]:
        inv = solve_mod_inverse(square, prime)
        if inv is not None:
            break
    else:
        raise ArithmeticError("singular support")
    den = lcm(*(b.denominator for b in rhs))
    target = np.array([int(b*den) for b in rhs], dtype=object)
    residual = target[indices].copy()
    x = np.zeros(len(indices), dtype=object)
    modulus = 1
    # Integer digit products here are smaller than 2**53.
    inv = inv.astype(float)
    for step in range(1, 601):
        digit = np.rint(inv @ np.asarray(residual % prime, dtype=float)).astype(np.int64) % prime
        residual = (residual - square @ digit) // prime
        x += modulus * digit.astype(object)
        modulus *= prime
        if step % 12:
            continue
        sample = [rational_reconstruction(v, modulus) for v in x[::max(1,len(x)//12)]]
        if None in sample:
            continue
        common = lcm(*(v.denominator for v in sample))
        if common.bit_length()*2 > modulus.bit_length():
            continue
        reduced = [rational_reconstruction(v, modulus) for v in x]
        if None in reduced:
            continue
        common = lcm(*(v.denominator for v in reduced))
        weights = np.array([int(v*common) for v in reduced], dtype=object)
        if np.array_equal(matrix.astype(object) @ weights, target*common) and min(weights)>=0:
            return weights
    raise ArithmeticError("failed to recover weights")


def generate(end, width, sample_size, seed):
    p = profile(end)
    sites = [i for i in range(1, end+1) if p[i]]
    rng = np.random.default_rng(seed)
    sampled = rng.random((sample_size,len(sites))) < np.array([float(p[i]) for i in sites])
    masks = np.unique(sampled.astype(np.int64) @ (1 << np.array(sites)))
    for n in range(end-width+1, end+1):
        count = 2*((masks>>n)&1)
        for i in range(1,(n+1)//2):
            count += 2*((masks>>i)&(masks>>(n-i))&1)
        if not n%2:
            count += (masks>>(n//2))&1
        masks = masks[(count>=int(n>=37)) & (count<=3)]
    monomials = [()] + [(i,) for i in sites] + list(combinations(sites,2))
    bits = np.array([sum(1<<i for i in c) for c in monomials])
    matrix = ((bits[:,None]&masks) == bits[:,None]).astype(np.int8)
    rhs = [F(1)] + [p[i] for i in sites] + [p[i]*p[j] for i,j in combinations(sites,2)]
    print("candidate atoms", len(masks), "moments", len(rhs), flush=True)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", OptimizeWarning)
        lp = linprog(np.zeros(len(masks)), A_eq=csr_matrix(matrix), b_eq=np.array(rhs,float),
                     method="highs-ipm",options={"threads":1,"time_limit":140})
    print(lp.message, flush=True)
    if not lp.success:
        return
    selected = lp.x>1e-10
    weights = lift(matrix[:,selected],rhs)
    atoms = [[int(m)|1,int(v)] for m,v in zip(masks[selected],weights) if v]
    path = Path(f"r3_window_{end}_{width}.json")
    path.write_text(json.dumps(atoms,separators=(',',':'))+'\n')
    print("exact atoms",len(atoms), flush=True)


if __name__ == "__main__":
    generate(*map(int,sys.argv[1:]))
