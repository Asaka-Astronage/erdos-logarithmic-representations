"""Independent exact checker (written from FULL_REPORT §3-4 only, without reading check_analytic.py).
Usage: python3 check_limsup8_opus.py path/to/analytic32.json [packing] [order]
packing: 'upper' (row-major upper triangle) or 'lower' (row-major lower triangle)
order:   'asc' (I_k by i ascending, J_g by j ascending) or 'desc'
"""
import json, sys
from fractions import Fraction as F
from math import comb

path = sys.argv[1]
packing = sys.argv[2] if len(sys.argv) > 2 else 'upper'
order = sys.argv[3] if len(sys.argv) > 3 else 'asc'
D = json.load(open(path))
d = D['degree']; den = D['den']; blocks = D['blocks']
assert len(blocks) == 2 * (d + 1)
rho = F(31, 32); Cs = F(134, 125); eps = F(1, 100)
c = [F(comb(2 * i, i), 4 ** i) for i in range(d + 1)]

def I(k):
    L = [(i, k - i) for i in range(0, k // 2 + 1)]
    return L if order == 'asc' else L[::-1]
def J(g):
    L = [(j + g, j) for j in range(0, (d - g) // 2 + 1)]
    return L if order == 'asc' else L[::-1]
def h(p):
    return 1 if p[0] == p[1] else 2

def unpack(vec, n):
    M = [[None] * n for _ in range(n)]
    it = iter(vec)
    for r in range(n):
        cols = range(r, n) if packing == 'upper' else range(0, r + 1)
        for s in cols:
            x = F(next(it), den)
            M[r][s] = x; M[s][r] = x
    rest = list(it); assert not rest
    return M

def is_pd(M):
    # exact Gaussian elimination (LDL^T); PD iff all pivots > 0
    n = len(M); A = [row[:] for row in M]
    for k in range(n):
        if A[k][k] <= 0: return False
        for r in range(k + 1, n):
            f = A[r][k] / A[k][k]
            if f:
                for s in range(k + 1, n):
                    A[r][s] -= f * A[k][s]
    return True

Ys, Zs = [], []
for k in range(d + 1):
    idx = I(k); n = len(idx); assert len(blocks[k]) == n * (n + 1) // 2
    Ys.append((idx, unpack(blocks[k], n)))
for g in range(d + 1):
    idx = J(g); n = len(idx); assert len(blocks[d + 1 + g]) == n * (n + 1) // 2
    Zs.append((idx, unpack(blocks[d + 1 + g], n)))

# (a) PD check of Y + eps*diag(h rho^{i+j})
allpd = True
for idx, M in Ys + Zs:
    A = [row[:] for row in M]
    for t, p in enumerate(idx):
        A[t][t] += eps * h(p) * rho ** (p[0] + p[1])
    if not is_pd(A): allpd = False
print('all 66 shifted blocks PD:', allpd)
lowbound = -2 * eps * Cs / (1 - rho)   # S >= this, using both lines of (8)
print('lower bound for S:', lowbound, float(lowbound))

# (b) express S as linear form in P entries + constant
srt = lambda a, b: (a, b) if a <= b else (b, a)
# coefficient dict: coef[k][(p,q)] for unordered position, store full symmetric matrix coefficient
pos = {}
for k in range(d + 1):
    pos[k] = {p: t for t, p in enumerate(I(k))}
Yt = [[[F(0)] * len(I(k)) for _ in I(k)] for k in range(d + 1)]
for k, (idx, M) in enumerate(Ys):
    for a in range(len(idx)):
        for b in range(len(idx)):
            Yt[k][pos[k][idx[a]]][pos[k][idx[b]]] += M[a][b]
const = F(0)
for g, (idx, M) in enumerate(Zs):
    for a, (i, j) in enumerate(idx):
        for b, (u, v) in enumerate(idx):
            k = i + v; assert k == j + u and k <= d
            p = srt(i, v); q = srt(j, u)
            # tr(Z H) = sum_{a,b} Z[a,b] H[a,b]; H[a,b]=P_k[p,q] (P symmetric) - [g=0] c_i c_u
            # distribute symmetrically so Yt stays symmetric
            Yt[k][pos[k][p]][pos[k][q]] += M[a][b] / 2
            Yt[k][pos[k][q]][pos[k][p]] += M[a][b] / 2
            if g == 0:
                const -= M[a][b] * c[i] * c[u]
print('constant from centering:', float(const))
# subtract lambda_k * h h^T, lambda_k by least squares
Mb = Cs / ((1 - rho) * rho ** d)   # |P_k[p,q]| <= Mb
tot_lam = F(0); resid_l1 = F(0)
for k in range(d + 1):
    idx = I(k); hv = [h(p) for p in idx]
    num = sum(Yt[k][a][b] * hv[a] * hv[b] for a in range(len(idx)) for b in range(len(idx)))
    dnm = sum((hv[a] * hv[b]) ** 2 for a in range(len(idx)) for b in range(len(idx)))
    lam = num / dnm
    tot_lam += lam
    for a in range(len(idx)):
        for b in range(len(idx)):
            resid_l1 += abs(Yt[k][a][b] - lam * hv[a] * hv[b])
constant_total = const + Cs * tot_lam
print('constant total (centering + C* sum lambda):', float(constant_total), '')
print('residual L1 coefficient sum:', float(resid_l1))
resid_bound = resid_l1 * Mb
print('residual bound |R| <=', float(resid_bound), ' (Mb=', float(Mb), ')')
upper = constant_total + resid_bound
print('S <=', float(upper), ' ; S >=', float(lowbound))
print('CONTRADICTION (S_upper < S_lower):', allpd and upper < lowbound, ' gap', float(lowbound - upper))

if not (allpd and upper < lowbound):
    sys.exit(1)
