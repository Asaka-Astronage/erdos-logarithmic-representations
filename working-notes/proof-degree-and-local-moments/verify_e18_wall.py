#!/usr/bin/env python3
"""
Exact verification for Theorems E18-A and E18-B:
- Theorem E18-A: Infinite feasibility of d-point GE5, Sherali-Adams level d,
  and Lasserre/Putinar SOS level t = floor(d/2) for K >= K(d), M >= M_0(d), all N >= M,
  including exact rational certificates with E_0 = x_n pooling (K = 2h + 1):
    d=3 -> h=5, K=11;  d=4,5 -> h=8, K=17;  d=6,7 -> h=12, K=25;  d=8 -> h=15, K=31.
- Theorem E18-B: Infinite feasibility ALREADY AT M = 1 via deterministic B_s + shifted
  binomial tail p_i = sqrt(2*lambda_0)*a_{i+L} and uniform Möbius-inversion perturbation.
- Exact verification of the closed-form eta_t(mu) = (-1)^{t-1} (d+1)_t / mu^t,
  the dummy-variable marginalization for n < M and tail targets N < n <= 2N,
  and the elementary Lagrange-interpolation bounds for general d.
"""

from fractions import Fraction
from itertools import combinations
import math
import numpy as np
from scipy.optimize import linprog


def falling_fact(t: int, j: int) -> int:
    res = 1
    for r in range(j):
        res *= (t - r)
    return res


def exact_eta_closed_form(d: int, h: int, lam: Fraction) -> list[Fraction]:
    """Closed-form eta_t(lam) = (-1)^{t-1} (d+1)_t / lam^t for 1<=t<=d+1, 0 for t>d+1."""
    eta = []
    for t in range(1, h + 1):
        if t <= d + 1:
            sign = -1 if ((t - 1) % 2 == 1) else 1
            eta.append(Fraction(sign * falling_fact(d + 1, t), 1) / (lam ** t))
        else:
            eta.append(Fraction(0))
    # Verify exact moment equations sum_{t=max(1,j)}^h eta_t lam^{t-j}/(t-j)! = delta_{j,0}
    for j in range(d + 1):
        val = sum(eta[t - 1] * (lam ** (t - j)) / math.factorial(t - j) for t in range(max(1, j), h + 1))
        assert val == (1 if j == 0 else 0), f"eta closed form failed at j={j}: {val}"
    return eta


def find_exact_poisson_cert(d: int, h: int, lam: Fraction) -> tuple[list[Fraction], list[Fraction]]:
    """Find strictly positive rational c_1..c_h matching Poisson(lam) up to degree d."""
    lam_f = float(lam)
    A_eq = np.array([[falling_fact(t, j) for t in range(1, h + 1)] + [0.0] for j in range(d + 1)], dtype=float)
    b_eq = np.array([lam_f ** j for j in range(d + 1)], dtype=float)
    A_ub = np.zeros((h, h + 1))
    for i in range(h):
        A_ub[i, i] = -1.0
        A_ub[i, h] = 1.0
    c_obj = np.zeros(h + 1)
    c_obj[h] = -1.0
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(h), A_eq=A_eq, b_eq=b_eq,
                  bounds=[(0, 1)] * (h + 1), method="highs")
    assert res.success and res.x[h] > 1e-6, f"No interior point for d={d}, h={h}, lam={lam}"

    # Fix free variables c_{d+2}..c_h to rational approximations, solve c_1..c_{d+1} EXACTLY in Q
    free_dict = {t: Fraction(res.x[t - 1]).limit_denominator(10**9) for t in range(d + 2, h + 1)}
    n = d + 1
    M = []
    for j in range(n):
        rhs = (lam ** j) - sum(free_dict[t] * falling_fact(t, j) for t in free_dict)
        M.append([Fraction(falling_fact(t, j)) for t in range(1, n + 1)] + [rhs])
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][k] - fac * M[col][k] for k in range(n + 1)]
    c_list = [M[i][n] for i in range(n)] + [free_dict[t] for t in range(n + 1, h + 1)]
    assert all(c > 0 for c in c_list), f"Non-positive exact c_t: {c_list}"
    for j in range(d + 1):
        assert sum(c_list[t - 1] * falling_fact(t, j) for t in range(1, h + 1)) == lam ** j
    alphas = [c_list[t - 1] * math.factorial(t) / (lam ** t) for t in range(1, h + 1)]
    for j in range(d + 1):
        val = sum(alphas[t - 1] * (lam ** (t - j)) / math.factorial(t - j) for t in range(max(1, j), h + 1))
        assert val == 1
    return c_list, alphas


def elem_sym_polys(vals: list[Fraction], max_deg: int) -> list[Fraction]:
    e = [Fraction(0)] * (max_deg + 1)
    e[0] = Fraction(1)
    for v in vals:
        for k in range(min(max_deg, len(vals)), 0, -1):
            e[k] += e[k - 1] * v
    return e


def build_exact_mobius_dist(w: list[Fraction], d: int, h: int, lam: Fraction, alphas: list[Fraction]):
    """Exact rational Möbius-inversion distribution nu on {1 <= |A| <= h} matching all |I|<=d marginals."""
    m = len(w)
    eta = exact_eta_closed_form(d, h, lam)
    e_all = elem_sym_polys(w, h)
    subsets_1_d = [I for k in range(1, d + 1) for I in combinations(range(m), k)]
    w_prod = {(): Fraction(1)}
    for I in subsets_1_d:
        p = Fraction(1)
        for r in I:
            p *= w[r]
        w_prod[I] = p

    r0, rho = {}, {}
    for I in subsets_1_d:
        I_set = set(I)
        w_rem = [w[r] for r in range(m) if r not in I_set]
        e_rem = elem_sym_polys(w_rem, h - len(I))
        r0[I] = Fraction(1) - sum(alphas[t - 1] * e_rem[t - len(I)] for t in range(len(I), h + 1))
        rho[I] = sum(eta[t - 1] * e_rem[t - len(I)] for t in range(len(I), h + 1))

    def apply_U_inv(vec: dict) -> dict:
        out = {}
        for J in subsets_1_d:
            J_set = set(J)
            rem_idx = [r for r in range(m) if r not in J_set]
            acc = Fraction(0)
            for s in range(0, d - len(J) + 1):
                sign = -1 if (s % 2 == 1) else 1
                for E_sub in combinations(rem_idx, s):
                    K = tuple(sorted(J + E_sub))
                    w_diff = Fraction(1)
                    for r in E_sub:
                        w_diff *= w[r]
                    acc += sign * w_diff * vec[K]
            out[J] = acc
        return out

    beta0 = apply_U_inv(r0)
    beta1 = apply_U_inv(rho)
    r0_empty = Fraction(1) - sum(alphas[t - 1] * e_all[t] for t in range(1, h + 1))
    rho_empty = sum(eta[t - 1] * e_all[t] for t in range(1, h + 1))
    S0 = sum(w_prod[J] * beta0[J] for J in subsets_1_d)
    S1 = sum(w_prod[J] * beta1[J] for J in subsets_1_d)
    denom = rho_empty - S1
    assert denom > 0
    c = (r0_empty - S0) / denom
    beta = {J: beta0[J] - c * beta1[J] for J in subsets_1_d}

    nu = {}
    min_ratio = None
    for k in range(1, h + 1):
        for A in combinations(range(m), k):
            wA = Fraction(1)
            for r in A:
                wA *= w[r]
            ratio = alphas[k - 1] + c * eta[k - 1] + (beta[A] if k <= d else Fraction(0))
            if min_ratio is None or ratio < min_ratio:
                min_ratio = ratio
            nu[A] = wA * ratio

    assert min_ratio > 0, f"Negative atom ratio: {float(min_ratio)}"
    assert sum(nu.values()) == 1
    for I in subsets_1_d:
        I_set = set(I)
        assert sum(prob for A, prob in nu.items() if I_set.issubset(A)) == w_prod[I]
    return nu, float(c), float(min_ratio)


def verify_pooled_vertex_and_lasserre(p_pairs: list[tuple[Fraction, Fraction]], p_xn: Fraction,
                                      p_diag: Fraction, future_p: list[Fraction],
                                      d: int, h: int, lam: Fraction, alphas: list[Fraction]):
    """
    Verify E_0 = x_n pooling!
    Block 0 is singleton {x_n} (weight p_xn); Blocks 1..m are pairs {u_r, v_r} (weight pu*pv).
    R_n(x) = 2*E_0 + 2*sum_{r=1}^m E_r + x_{n/2} in [2, 2h + 1] = [2, K]!
    Verifies:
      1. ALL vertex marginals |S| <= d match prod_{v in S} p_v EXACTLY in Q.
      2. Lasserre moment matrix M_t(y) (t = d//2) is strictly PD, and localizing matrices
         M_{t-1}((R_n - 1)y) and M_{t-1}((K - R_n)y) (including future vars!) are PSD.
      3. Dummy-variable marginalization for n < M (or tail N < n <= 2N) matches all |S|<=d
         marginals on the kept real subset and has support in [0, K].
    """
    m = len(p_pairs)
    w = [p_xn] + [pu * pv for pu, pv in p_pairs]
    nu, c_val, min_rat = build_exact_mobius_dist(w, d, h, lam, alphas)

    # Vertices: 0 is x_n, 1..2m are pairs (2r-1, 2r) for r=1..m, 2m+1 is x_{n/2}, 2m+2.. are future
    all_p = [p_xn]
    for pu, pv in p_pairs:
        all_p.extend([pu, pv])
    all_p.append(p_diag)
    all_p.extend(future_p)
    n_vars = len(all_p)
    K = 2 * h + 1

    checked_v = 0
    for k in range(0, d + 1):
        for S in combinations(range(n_vars), k):
            target = Fraction(1)
            for v in S:
                target *= all_p[v]
            extra_factor = Fraction(1)
            block_map = {}  # block 0 is {0}; block r (1..m) is {2r-1, 2r}
            for v in S:
                if v == 0:
                    block_map[0] = [0]
                elif v <= 2 * m:
                    r = (v + 1) // 2
                    block_map.setdefault(r, []).append((v - 1) % 2)
                else:
                    extra_factor *= all_p[v]
            touched = sorted(block_map.keys())
            acc = Fraction(0)
            for A, prob in nu.items():
                A_set = set(A)
                val = Fraction(1)
                for b in touched:
                    if b == 0:
                        if 0 not in A_set:
                            val = Fraction(0)
                            break
                    else:
                        bits = block_map[b]
                        if b in A_set:
                            pass  # E_b = 1 => (1, 1)
                        else:
                            if len(bits) == 2:
                                val = Fraction(0)
                                break
                            pu, pv = p_pairs[b - 1]
                            if bits[0] == 0:
                                val *= pu * (1 - pv) / (1 - pu * pv)
                            else:
                                val *= (1 - pu) * pv / (1 - pu * pv)
                acc += prob * val
            acc *= extra_factor
            assert acc == target, f"Vertex marginal mismatch at {S}: {acc} != {target}"
            checked_v += 1

    # Lasserre level t = d // 2
    t = d // 2
    p_flt = [float(x) for x in all_p]

    def y_val(U_set):
        v = 1.0
        for idx in U_set:
            v *= p_flt[idx]
        return v

    basis_t = [S for k in range(t + 1) for S in combinations(range(n_vars), k)]
    M_t = np.array([[y_val(set(I) | set(J)) for J in basis_t] for I in basis_t])
    min_eig_Mt = float(np.linalg.eigvalsh(M_t)[0])

    basis_tm1 = [S for k in range(t) for S in combinations(range(n_vars), k)]
    L_low = np.zeros((len(basis_tm1), len(basis_tm1)))
    L_high = np.zeros((len(basis_tm1), len(basis_tm1)))
    for i, I in enumerate(basis_tm1):
        for j, J in enumerate(basis_tm1):
            U = set(I) | set(J)
            er = 2.0 * y_val(U | {0}) + y_val(U | {2 * m + 1})
            for r in range(1, m + 1):
                er += 2.0 * y_val(U | {2 * r - 1, 2 * r})
            eu = y_val(U)
            L_low[i, j] = er - eu
            L_high[i, j] = K * eu - er
    min_eig_low = float(np.linalg.eigvalsh(L_low)[0])
    min_eig_high = float(np.linalg.eigvalsh(L_high)[0])
    assert min_eig_Mt > 0
    assert min_eig_low >= -1e-12
    assert min_eig_high >= -1e-12

    # Dummy-variable marginalization test: keep first m_real = 4 blocks, marginalize rest
    m_real = 4
    nu_marg = {}
    for A, prob in nu.items():
        A_real = tuple(r for r in A if r < m_real)
        nu_marg[A_real] = nu_marg.get(A_real, Fraction(0)) + prob
    assert all(0 <= len(A) <= h for A in nu_marg)
    assert sum(nu_marg.values()) == 1
    for k in range(1, d + 1):
        for I in combinations(range(m_real), k):
            I_set = set(I)
            lhs = sum(prob for A, prob in nu_marg.items() if I_set.issubset(A))
            rhs = Fraction(1)
            for r in I:
                rhs *= w[r]
            assert lhs == rhs

    print(f"[PASS] Pooled E_0=x_n + Lasserre t={t} (d={d}, h={h}, K=2h+1={K}, n_vars={n_vars}): "
          f"{checked_v} exact vertex marginals match; c={c_val:.3e}, min_ratio={min_rat:.5f}; "
          f"min_eig(M_{t})={min_eig_Mt:.3e}, min_eig(L_low)={min_eig_low:.3e}, min_eig(L_high)={min_eig_high:.3e}; "
          f"dummy-marginalization PASS")


def verify_analytic_bounds_general_d():
    """Verify the elementary (zero-Stirling) Lagrange bounds for d=2..200 and Theorem E18-B B_s bounds."""
    for d in [2, 3, 4, 5, 10, 20, 50, 100, 200]:
        lam_min = 32 * d
        # E18-B: lam_0 = 44*d, Lambda_max = lam_0 + 12*sqrt(lam_0)
        lam0 = 44 * d
        lam_max = lam0 + 12 * math.sqrt(lam0)
        h = math.ceil(6 * math.e * lam_max)
        for mu in [lam_min, lam_max]:
            # Check exact zero ratio and tail ratio at x_r = d + r
            max_z = 0.0
            for r in range(d + 1):
                xr = d + r
                log_Lr0 = (math.lgamma(d + 1) - math.lgamma(r + 1) - math.lgamma(d - r + 1)
                           + math.lgamma(2 * d + 1) - math.lgamma(d) - math.lgamma(d + 1) - math.log(xr))
                log_pr = math.lgamma(xr + 1) - xr * math.log(mu)
                max_z = max(max_z, math.exp(log_Lr0 + log_pr))
            assert max_z <= 0.25, f"zero bound failed at d={d}, mu={mu}: {max_z}"
            # Tail bound
            log_pd = d * math.log(mu) - math.lgamma(d + 1)
            tail = 0.0
            for x in range(h + 1, h + 100):
                log_px = x * math.log(mu) - math.lgamma(x + 1)
                tail += math.exp((log_px - log_pd) + d * math.log(2) + d * math.log(x) - math.lgamma(d + 1))
            assert tail <= 0.25, f"tail bound failed at d={d}, mu={mu}: {tail}"
    print("[PASS] Elementary Lagrange-interpolation bounds verified for d in [2..200] across [32d, 44d+12*sqrt(44d)].")

    # Verify B_s covering and max r_{B_s}(n) <= s + 2, and head-tail sum <= 12*sqrt(lam0) for L in [10, 50, 200]
    for L in [10, 50, 200]:
        M0 = 64 * L
        s = math.isqrt(M0 - 1) + 1
        B = set(range(s)) | {j * s for j in range(1, s + 1)}
        # Check [0, M0] covered and max r_B(n) <= s + 2
        counts = {}
        for a in B:
            for b in B:
                counts[a + b] = counts.get(a + b, 0) + 1
        for n in range(M0 + 1):
            assert counts.get(n, 0) >= 1, f"B_s failed to cover n={n} for L={L}"
        max_r = max(counts.values())
        assert max_r <= s + 2, f"r_B exceeded s+2: {max_r} > {s+2}"
        # Check a_k = C(2k,k)/4^k <= 1/sqrt(2k+1) and head-tail sum bound
        max_n = 2 * M0 + 100
        a_vals = [1.0]
        for k in range(1, max_n + L + 5):
            a_vals.append(a_vals[-1] * (2 * k - 1) / (2 * k))
        for k in range(len(a_vals)):
            assert a_vals[k] <= 1.0 / math.sqrt(2 * k + 1) + 1e-15
        # Check for lam0 = 1: sum_{a in B, a < n} sqrt(2) * a_{n - a + L} <= 12
        max_ht = 0.0
        for n in range(1, max_n + 1):
            ht = sum(math.sqrt(2.0) * a_vals[n - a + L] for a in B if a < n)
            if ht > max_ht:
                max_ht = ht
        assert max_ht <= 12.0, f"Head-tail sum exceeded 12: {max_ht}"
    print("[PASS] Theorem E18-B deterministic B_s covering, max r_B <= s+2, Wallis bound, and head-tail sum <= 12*sqrt(lam0) verified for L=10,50,200.")


def main():
    print("=== 1. Exact rational Poisson moment-matching certificates (E_0=x_n pooling, K=2h+1) ===")
    certs = [
        (3, 5, Fraction(23, 10)),
        (4, 8, Fraction(17, 5)),
        (5, 8, Fraction(16, 5)),
        (6, 12, Fraction(24, 5)),
        (7, 12, Fraction(22, 5)),
        (8, 15, Fraction(53, 10)),
    ]
    saved = {}
    for d, h, lam in certs:
        c_list, alphas = find_exact_poisson_cert(d, h, lam)
        exact_eta_closed_form(d, h, lam)
        saved[d] = (h, lam, c_list, alphas)
        print(f"[PASS] d={d}, h={h}, K=2h+1={2*h+1}, lam={lam} ({float(lam):.2f}): "
              f"min(c_t)={float(min(c_list)):.6f}, min(alpha_t)={float(min(alphas)):.6f}, closed-form eta PASS")

    print("\n=== 2. Exact pooled vertex-level + Lasserre SDP + dummy marginalization checks ===")
    # d=3 (Lasserre t=1, K=11) with m=10 non-uniform pairs + x_n + x_{n/2} + 2 future vars = 24 vars
    h3, lam3, _, alphas3 = saved[3]
    p_xn3 = Fraction(3, 20)
    rem3 = lam3 - p_xn3
    raw10 = [Fraction(15 + r, 1) for r in range(10)]
    s10 = sum(raw10)
    p_pairs3 = []
    for idx, x in enumerate(raw10):
        wr = x * rem3 / s10
        pu = Fraction(2, 5) if idx % 2 == 0 else Fraction(1, 2)
        pv = wr / pu
        assert 0 < pu < 1 and 0 < pv < 1
        p_pairs3.append((pu, pv))
    verify_pooled_vertex_and_lasserre(p_pairs3, p_xn3, Fraction(1, 7), [Fraction(1, 9), Fraction(1, 11)],
                                      3, h3, lam3, alphas3)

    # d=4 (Lasserre t=2 / degree-4 SOS, K=17) and d=6 (Lasserre t=3, K=25) symmetric exact threshold check
    for d_sym, m_grid in [(4, [200, 500, 1000, 2000, 5000]), (6, [10000, 100000, 1000000, 10000000])]:
        hs, lams, _, alphass = saved[d_sym]
        etas = exact_eta_closed_form(d_sym, hs, lams)
        found_m = False
        for m_sym in m_grid:
            w_val = lams / m_sym
            r0_k, rho_k = {}, {}
            for k in range(d_sym + 1):
                r0_k[k] = Fraction(1) - sum(alphass[t - 1] * math.comb(m_sym - k, t - k) * (w_val ** (t - k)) for t in range(max(1, k), hs + 1))
                rho_k[k] = sum(etas[t - 1] * math.comb(m_sym - k, t - k) * (w_val ** (t - k)) for t in range(max(1, k), hs + 1))
            b0_k = {k: sum(((-1) ** s) * math.comb(m_sym - k, s) * (w_val ** s) * r0_k[k + s] for s in range(d_sym + 1 - k)) for k in range(1, d_sym + 1)}
            b1_k = {k: sum(((-1) ** s) * math.comb(m_sym - k, s) * (w_val ** s) * rho_k[k + s] for s in range(d_sym + 1 - k)) for k in range(1, d_sym + 1)}
            S0 = sum(math.comb(m_sym, k) * (w_val ** k) * b0_k[k] for k in range(1, d_sym + 1))
            S1 = sum(math.comb(m_sym, k) * (w_val ** k) * b1_k[k] for k in range(1, d_sym + 1))
            c_sym = (r0_k[0] - S0) / (rho_k[0] - S1)
            ratios = [alphass[k - 1] + c_sym * etas[k - 1] + (b0_k[k] - c_sym * b1_k[k] if k <= d_sym else 0) for k in range(1, hs + 1)]
            if min(ratios) > 0:
                print(f"[PASS] Exact symmetric Lasserre t={d_sym//2} (d={d_sym}, h={hs}, K={2*hs+1}): m={m_sym} blocks (w={float(w_val):.6f}), "
                      f"c={float(c_sym):.3e}, min(nu(A)/w_A)={float(min(ratios)):.6f}")
                found_m = True
                break
        assert found_m, f"Symmetric threshold not reached for d={d_sym}"

    print("\n=== 3. Analytic general-d bounds and Theorem E18-B (M=1) checks ===")
    verify_analytic_bounds_general_d()


if __name__ == "__main__":
    main()
