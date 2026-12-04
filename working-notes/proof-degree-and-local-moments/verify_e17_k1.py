#!/usr/bin/env python3
"""
Exact verification for Theorem E17-B (K=1 degree-4 elimination for NS and PC/PCR):
1. Exact mod-p rank check of the weight-decomposed syzygy map delta_W for b=1 (M>=7) and b=2 (M>=10)
   across ALL weights W and finite N >= M (using exact F_p Gaussian elimination, p > N + 2).
2. Positive control: K=1, M=5, N=10 over F_19 HAS a degree-4 NS/PC refutation (matching et_ge2_r2),
   while K=1, M=10, N=12 over F_17 has ZERO extra syzygies and NO degree-4 PC refutation.
3. Exact check of the dimension-counting threshold M_dim(b) where cols - koszul <= rows for all W
   at b=1, 2, 3, 4, 5 (illustrating the M ~ b^2 / e barrier for the top-degree syzygy method).
"""

from itertools import combinations
import math


def partitions_distinct(W, k, min_val=1, max_val=None):
    if max_val is None:
        max_val = W
    if k == 0:
        return [()] if W == 0 else []
    if k == 1:
        return [(W,)] if min_val <= W <= max_val else []
    out = []
    for v in range(min_val, min(W, max_val) + 1):
        rem = W - v
        if rem < (k - 1) * (v + 1) + (k - 1) * (k - 2) // 2:
            break
        if rem > (k - 1) * max_val - (k - 1) * (k - 2) // 2:
            continue
        for tail in partitions_distinct(rem, k - 1, v + 1, max_val):
            out.append((v,) + tail)
    return out


def rank_mod_p(rows_sparse: list[dict[int, int]], p: int) -> int:
    """Exact rank of sparse matrix over F_p."""
    pivots = {}
    for row in rows_sparse:
        cur = {c: v % p for c, v in row.items() if v % p != 0}
        while cur:
            col = min(cur.keys())
            if col not in pivots:
                inv = pow(cur[col], p - 2, p)
                pivots[col] = {c: (v * inv) % p for c, v in cur.items()}
                break
            fac = cur[col]
            prow = pivots[col]
            for c, pv in prow.items():
                nv = (cur.get(c, 0) - fac * pv) % p
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv
    return len(pivots)


def next_prime(n: int) -> int:
    x = max(2, n)
    while True:
        if all(x % d != 0 for d in range(2, math.isqrt(x) + 1)):
            return x
        x += 1


def verify_k1_exact_mod_p(b: int, M_range, max_span: int):
    """Exact mod-p verification that ker(delta_W) = Koszul for all M in M_range, all N in [M, M+max_span], all W."""
    total_blocks = 0
    for M in M_range:
        for N in range(M, M + max_span + 1):
            p = next_prime(N + 3)
            max_W = (b + 2) * N - (b + 2) * (b + 1) // 2
            min_W = M + b * (b + 1) // 2
            for W in range(min_W, max_W + 1):
                targets = [n for n in range(M, min(N, W) + 1)]
                cols = [(n, S) for n in targets for S in partitions_distinct(W - n, b, 1, N)]
                if not cols:
                    continue
                rows = partitions_distinct(W, b + 2, 1, N)
                row_idx = {r: i for i, r in enumerate(rows)}
                # Build transpose (each column as sparse row in R^{len(rows)}) for rank_mod_p
                col_vecs = []
                for n, S in cols:
                    Sset = set(S)
                    d = {}
                    for a in range(1, (n + 1) // 2):
                        c = n - a
                        if c <= N and a not in Sset and c not in Sset:
                            U = tuple(sorted(S + (a, c)))
                            ri = row_idx[U]
                            d[ri] = (d.get(ri, 0) + 1) % p
                    col_vecs.append(d)
                rk = rank_mod_p(col_vecs, p)
                nullity = len(cols) - rk
                if b == 1:
                    koszul = 0
                elif b == 2:
                    koszul = sum(1 for i, n1 in enumerate(targets) for n2 in targets[i + 1:] if n1 + n2 == W)
                else:
                    raise ValueError("b > 2 not handled here")
                assert nullity == koszul, f"EXTRA syzygy at b={b}, M={M}, N={N}, W={W}, p={p}: null={nullity}, kosz={koszul}"
                total_blocks += 1
    print(f"[PASS] Exact F_p (p > N+2) verification for b={b}, M in {list(M_range)}, span 0..{max_span}: "
          f"all {total_blocks} weight blocks have ZERO extra syzygies!")


def check_pc_deg4(M: int, N: int, p: int) -> tuple[int, int, bool]:
    """Compute exact dim(Static NS deg<=4), dim(Dynamic PC deg<=4), and whether 1 is derivable over F_p."""
    d = 4
    basis_dec = []
    for k in range(d, -1, -1):
        basis_dec.extend(combinations(range(1, N + 1), k))
    bidx = {S: i for i, S in enumerate(basis_dec)}
    deg_le_3_start = math.comb(N, 4)

    def poly_fn(n):
        v = {bidx[()]: (-1) % p, bidx[(n,)]: 2 % p}
        if n % 2 == 0:
            v[bidx[(n // 2,)]] = (v.get(bidx[(n // 2,)], 0) + 1) % p
        for a in range(1, (n + 1) // 2):
            v[bidx[(a, n - a)]] = 2 % p
        return {k: val for k, val in v.items() if val != 0}

    def mul_x(poly, x):
        out = {}
        for idx, val in poly.items():
            S = basis_dec[idx]
            S2 = S if x in S else tuple(sorted(S + (x,)))
            i2 = bidx[S2]
            nv = (out.get(i2, 0) + val) % p
            if nv == 0:
                out.pop(i2, None)
            else:
                out[i2] = nv
        return out

    def insert(pivots, poly):
        cur = dict(poly)
        while cur:
            col = min(cur.keys())
            if col not in pivots:
                inv = pow(cur[col], p - 2, p)
                row = {c: (v * inv) % p for c, v in cur.items()}
                pivots[col] = row
                return True, col, row
            fac = cur[col]
            for c, pv in pivots[col].items():
                nv = (cur.get(c, 0) - fac * pv) % p
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv
        return False, -1, None

    # Static NS deg <= 4
    spivs = {}
    for n in range(M, N + 1):
        fn = poly_fn(n)
        for k in range(3):
            for S in combinations(range(1, N + 1), k):
                v = fn
                for x in S:
                    v = mul_x(v, x)
                insert(spivs, v)
    static_dim = len(spivs)

    # Dynamic PC deg <= 4
    ppivs = {}
    queue = []
    for n in range(M, N + 1):
        added, col, row = insert(ppivs, poly_fn(n))
        if added and col >= deg_le_3_start:
            queue.append(row)
    while queue:
        v = queue.pop()
        for x in range(1, N + 1):
            added, col, row = insert(ppivs, mul_x(v, x))
            if added and col >= deg_le_3_start:
                queue.append(row)
    pc_dim = len(ppivs)
    one_in_pc = bidx[()] in ppivs
    return static_dim, pc_dim, one_in_pc


def check_dimension_threshold():
    """Find smallest M where cols - koszul <= rows for all W (N = infty) for b = 1..4."""
    # Use DP for distinct partitions p_k(n)
    Wmax = 120
    # dp[k][w] = number of distinct partitions of w into k positive parts
    dp = [[0] * (Wmax + 1) for _ in range(8)]
    dp[0][0] = 1
    for v in range(1, Wmax + 1):
        for k in range(7, 0, -1):
            for w in range(Wmax, v - 1, -1):
                dp[k][w] += dp[k - 1][w - v]

    for b in range(1, 6):
        # For each M, check if sum_{n=M}^W dp[b][W-n] - koszul_lb <= dp[b+2][W] for all W <= Wmax
        # (Note: exact Koszul dim is C(T,2)*dp[b-2] minus C(T,3)*dp[b-4] + ... by alternating Euler characteristic!)
        for M in range(3, 50):
            ok = True
            for W in range(M + b * (b + 1) // 2, Wmax + 1):
                cols = sum(dp[b][W - n] for n in range(M, W + 1))
                # Alternating Koszul Euler characteristic bound (exact when Koszul complex is exact!)
                # sum_{j>=2} (-1)^j sum_{M<=n1<...<nj} dp[b - 2(j-1)][W - sum n_i]
                # For b <= 3, only j=2 exists! For b=4,5, j=2 and j=3 exist.
                # Compute exact number of unordered pairs (n1 < n2) >= M with n1+n2 = s:
                kz = 0
                if b >= 2:
                    for s in range(2 * M + 1, W + 1):
                        pairs = (s - 2 * M + 1) // 2  # count of M <= n1 < n2, n1+n2=s
                        kz += pairs * dp[b - 2][W - s]
                if b >= 4:
                    # subtract j=3: triples M <= n1 < n2 < n3, sum = s
                    for s in range(3 * M + 3, W + 1):
                        # count triples >= M summing to s = dp[3][s - 3*(M-1)]
                        s_shift = s - 3 * (M - 1)
                        triples = dp[3][s_shift] if 0 <= s_shift <= Wmax else 0
                        kz -= triples * dp[b - 4][W - s]
                rows = dp[b + 2][W]
                if cols - kz > rows:
                    ok = False
                    break
            if ok:
                print(f"  b={b}: dimension threshold M_dim(b) = {M}  (asymptotic b^2/e = {b*b/math.e:.2f})")
                break


def main():
    print("=== 1. Exact F_p (p > N+2) syzygy verification for b=1 (M=7..14) and b=2 (M=10..16) ===")
    verify_k1_exact_mod_p(1, range(7, 15), max_span=6)
    verify_k1_exact_mod_p(2, range(10, 17), max_span=4)

    print("\n=== 2. Positive & negative controls: Dynamic PC vs Static NS at degree 4 ===")
    s5, p5, in5 = check_pc_deg4(5, 10, 19)
    assert in5, "Expected degree-4 refutation at M=5, N=10, F_19!"
    print(f"[PASS] Positive control (K=1, M=5, N=10, F_19): dim(NS)={s5}, dim(PC)={p5}, 1 in ideal={in5}")

    for M, N, p in [(10, 12, 17), (11, 13, 19)]:
        s, pc, inc = check_pc_deg4(M, N, p)
        assert s == pc and not inc
        print(f"[PASS] Negative control (K=1, M={M}, N={N}, F_{p}): dim(NS)={s} == dim(PC)={pc}, 1 in ideal={inc}")

    print("\n=== 3. Exact dimension threshold M_dim(b) for K=1 top-degree syzygy map ===")
    check_dimension_threshold()


if __name__ == "__main__":
    main()
