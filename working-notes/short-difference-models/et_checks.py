import math
import cmath
import random

# ==============================================================================
# Known extremal prefixes from landmarks & greedy bounded-r1 generator
# ==============================================================================
P_K2 = [0, 1, 3, 5]                                                      # N(2)=5
P_K4 = [0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53]                # N(4)=55
P_K5 = [0, 1, 3, 4, 5, 6, 10, 15, 17, 23, 31, 39, 47, 55, 63]            # N(5)=69

def rep_counts(P, N_max=None):
    if N_max is None:
        N_max = 2 * max(P)
    r = [0] * (N_max + 1)
    for a in P:
        for b in P:
            if a + b <= N_max:
                r[a + b] += 1
    return r

def greedy_bounded_prefix(K, N_limit=400, seed=42):
    """
    Build a long prefix P subset [0, N_limit] with 1 <= r1(P, n) <= K for 0 <= n <= N_achieved
    by greedy covering of the smallest uncovered target n with a candidate minimizing max r1.
    """
    rng = random.Random(seed)
    P = [0]
    r = [0] * (2 * N_limit + 5)
    r[0] = 1
    n = 1
    while n <= N_limit:
        if r[n] >= 1:
            n += 1
            continue
        # Need to add x <= n such that n - x in P (or 2x = n) and adding x keeps all r <= K
        cands = []
        # Try x = n - a for a in P (and x = n//2 if n even)
        tried = set()
        for a in P:
            x = n - a
            if x in tried or x <= 0:
                continue
            tried.add(x)
            # Check if adding x violates r[s] <= K for any s <= N_limit (or globally!)
            # Check globally for strict B2[K] prefix!
            ok = True
            peak = 0
            if r[2 * x] + 1 > K:
                ok = False
            else:
                peak = max(peak, r[2 * x] + 1)
                for p in P:
                    nv = r[p + x] + 2
                    if nv > K:
                        ok = False
                        break
                    if nv > peak:
                        peak = nv
            if ok:
                # Score: prefer larger x? Or smaller peak?
                cands.append((peak, -x, x))
        if not cands:
            break
        # Pick candidate with smallest peak (break ties randomly among top few)
        cands.sort()
        best_peak = cands[0][0]
        top = [c for c in cands if c[0] == best_peak][:3]
        _, _, x = rng.choice(top)
        # Add x
        for p in P:
            r[p + x] += 2
        r[2 * x] += 1
        P.append(x)
        P.sort()
        n += 1
    return P, n - 1

# Generate greedy prefixes for K=6, 8, 10, 12
greedy_prefixes = {}
for K in [6, 8, 10, 12]:
    best_P, best_N = [], -1
    for s in range(15):
        P, N_ach = greedy_bounded_prefix(K, N_limit=600, seed=100*K + s)
        if N_ach > best_N:
            best_N, best_P = N_ach, P
    greedy_prefixes[K] = (best_P, best_N)

# ==============================================================================
# CHECK E1: Exact Carry-Split Identity (Proposition E1.1) & Carry-Free Fraction
# ==============================================================================
print("=" * 74)
print("CHECK E1: Base-B Carry-Split Identity & Carry-Free Coverage Fraction")
print("=" * 74)

def to_base(x, B, d):
    digs = []
    for _ in range(d):
        digs.append(x % B)
        x //= B
    return tuple(digs)

def check_carry_split(name, P, N, B):
    d = 1
    while B ** d <= N:
        d += 1
    # Verify Proposition E1.1 for every n in [0, N]:
    # r1(P, n) == sum_{c in {0,1}^{d-1}} r1(tilde_P, n_vec + Delta_B(c))
    r_direct = rep_counts(P, N)
    # Compute tilde_P + tilde_P in Z^d
    tilde_P = [to_base(a, B, d) for a in P if a < B ** d]
    r_vec = {}
    for u in tilde_P:
        for v in tilde_P:
            s = tuple(u[j] + v[j] for j in range(d))
            r_vec[s] = r_vec.get(s, 0) + 1
    max_err = 0
    cf_covered = 0
    total_cf_reps = 0
    total_reps = 0
    max_carry_run_needed = 0
    for n in range(N + 1):
        n_dig = to_base(n, B, d)
        sum_c = 0
        cf_r = r_vec.get(n_dig, 0)
        if cf_r > 0:
            cf_covered += 1
        total_cf_reps += cf_r
        total_reps += r_direct[n]
        min_run_for_n = d
        for cmask in range(1 << (d - 1)):
            c = [0] + [(cmask >> j) & 1 for j in range(d - 1)] + [0]
            target = tuple(n_dig[j] + c[j + 1] * B - c[j] for j in range(d))
            cnt = r_vec.get(target, 0)
            sum_c += cnt
            if cnt > 0:
                # max consecutive 1s in c[1..d-1]
                cur_r = best_r = 0
                for bit in c[1:-1]:
                    if bit:
                        cur_r += 1
                        if cur_r > best_r:
                            best_r = cur_r
                    else:
                        cur_r = 0
                if best_r < min_run_for_n:
                    min_run_for_n = best_r
        if min_run_for_n > max_carry_run_needed:
            max_carry_run_needed = min_run_for_n
        err = abs(sum_c - r_direct[n])
        if err > max_err:
            max_err = err
    print(f"{name:22s} | B={B} d={d} N={N:3d} |P|={len(P):2d} | id_err={max_err} | cf_cov={cf_covered/(N+1):.4f} | cf_rep_frac={total_cf_reps/total_reps:.4f} | max_min_carry_run={max_carry_run_needed}")

check_carry_split("Opt K=2 (N=5)", P_K2, 5, 2)
check_carry_split("Opt K=4 (N=55)", P_K4, 55, 2)
check_carry_split("Opt K=4 (N=55)", P_K4, 55, 4)
check_carry_split("Opt K=5 (N=69)", P_K5, 69, 2)
check_carry_split("Opt K=5 (N=69)", P_K5, 69, 4)
for K in [6, 8, 10, 12]:
    P, N_ach = greedy_prefixes[K]
    check_carry_split(f"Greedy K={K:2d} (N={N_ach})", P, N_ach, 2)
    check_carry_split(f"Greedy K={K:2d} (N={N_ach})", P, N_ach, 4)

# ==============================================================================
# CHECK E2: Complex Unit-Disk Mahler-Jensen Defect & L4/L2 Flatness
# ==============================================================================
print("\n" + "=" * 74)
print("CHECK E2: Generating Polynomial f_P(z) Mahler-Jensen Defect & L4/L2")
print("=" * 74)

def analyze_poly(name, P, N_cov, r_rad=None, M_grid=2048):
    """
    Compute on |z| = r (both r=1 and r=1-1/N):
      - L2 norm squared = f_P(r^2)
      - L4 norm^4 = sum r1(P, n)^2 r^{2n}
      - Geometric mean log M_r(f_P) = (1/2pi) int log|f_P(r e^{i theta})| dtheta = N_f(r) (since 0 in P!)
      - Mahler-Jensen defect = 0.5*log(f_P(r^2)) - N_f(r) >= 0
      - Fraction of angles where |f_P|^2 >= 0.5 * f_P(r^2)
    """
    if r_rad is None:
        r_rad = 1.0 - 1.0 / max(10, N_cov)
    # Evaluate f_P(z) on M_grid equally spaced angles
    # Use direct evaluation (|P| <= 60, M_grid=2048 -> ~1e5 ops, instant!)
    f_r2 = sum((r_rad ** (2 * a)) for a in P)
    log_sum = 0.0
    l4_sum = 0.0
    above_half = 0
    min_abs = 1e9
    max_abs = 0.0
    for k in range(M_grid):
        theta = 2.0 * math.pi * k / M_grid
        # z = r_rad * e^{i theta}
        re = 0.0
        im = 0.0
        for a in P:
            ra = r_rad ** a
            ang = a * theta
            re += ra * math.cos(ang)
            im += ra * math.sin(ang)
        abs2 = re * re + im * im
        if abs2 > 1e-30:
            log_sum += 0.5 * math.log(abs2)
        else:
            log_sum += -35.0
        l4_sum += abs2 * abs2
        if abs2 >= 0.5 * f_r2:
            above_half += 1
        if abs2 < min_abs:
            min_abs = abs2
        if abs2 > max_abs:
            max_abs = abs2
    N_f_r = log_sum / M_grid
    l4_ratio = math.sqrt((l4_sum / M_grid) / (f_r2 * f_r2))  # ||F||_L2 / ||F||_L1
    ub = 0.5 * math.log(f_r2)
    defect = ub - N_f_r
    print(f"{name:22s} | r={r_rad:.4f} |P|={len(P):2d} | N_f(r)={N_f_r:6.3f} <= 0.5log(L2)={ub:6.3f} | MJ_def={defect:6.3f} | L4^2/L2^2={l4_ratio:5.3f} | frac>=0.5={above_half/M_grid:.3f}")

analyze_poly("Opt K=4 (N=55)", P_K4, 55, r_rad=1.0)
analyze_poly("Opt K=4 (r=1-1/N)", P_K4, 55)
analyze_poly("Opt K=5 (N=69)", P_K5, 69, r_rad=1.0)
analyze_poly("Opt K=5 (r=1-1/N)", P_K5, 69)
for K in [6, 8, 10, 12]:
    P, N_ach = greedy_prefixes[K]
    analyze_poly(f"Greedy K={K:2d} (r=1)", P, N_ach, r_rad=1.0)
    analyze_poly(f"Greedy K={K:2d} (r=1-1/N)", P, N_ach)

# Compare with: (a) Sidon set up to N=400, (b) Moser even-binary-digits up to 400
def greedy_sidon(N_lim):
    S = [0]
    sums = {0}
    for x in range(1, N_lim + 1):
        ok = True
        for a in S:
            if (a + x) in sums:
                ok = False
                break
        if ok and (2 * x) not in sums:
            for a in S:
                sums.add(a + x)
            sums.add(2 * x)
            S.append(x)
    return S

S_sidon = greedy_sidon(300)
analyze_poly("Sidon (N=300, r=1)", S_sidon, 300, r_rad=1.0)
analyze_poly("Sidon (r=1-1/300)", S_sidon, 300)
# Moser set: integers using only even bit positions (0, 2, 4, 6, 8)
S_moser = []
for m in range(16):
    val = 0
    for b in range(4):
        if m & (1 << b):
            val |= (1 << (2 * b))
    S_moser.append(val)
analyze_poly("Moser A+2A (N=85,r=1)", S_moser, 85, r_rad=1.0)
analyze_poly("Moser (r=1-1/85)", S_moser, 85)

# ==============================================================================
# CHECK E3: Multi-Scale Short-Difference Growth & L2/L3 Control (Bloom 2025)
# ==============================================================================
print("\n" + "=" * 74)
print("CHECK E3: Multi-Scale Short Differences sum_{d<M} r_{A-A}(d) & L2/L3 Moments")
print("=" * 74)

def analyze_diffs(name, P, N_cov):
    P_cut = [a for a in P if a <= N_cov]
    M = max(4, int(math.sqrt(N_cov)))
    diff_cnt = {}
    for i in range(len(P_cut)):
        for j in range(i + 1, len(P_cut)):
            d = P_cut[j] - P_cut[i]
            diff_cnt[d] = diff_cnt.get(d, 0) + 1
    short_sum = sum(v for d, v in diff_cnt.items() if d < M)
    short_l2 = sum(v * v for d, v in diff_cnt.items() if d < M)
    short_l3 = sum(v * v * v for d, v in diff_cnt.items() if d < M)
    all_l2 = sum(v * v for v in diff_cnt.values())
    all_l3 = sum(v * v * v for v in diff_cnt.values())
    max_d = max(diff_cnt.values()) if diff_cnt else 0
    n_short_distinct = sum(1 for d in diff_cnt if d < M)
    # Theoretical lower bound from scales M..N_cov
    avg_short = short_sum / M
    print(f"{name:22s} | N={N_cov:3d} M={M:2d} |P|={len(P_cut):2d} | sum_short/M={avg_short:5.2f} (log2(N/M)={math.log2(N_cov/M):4.2f}) | dist_short={n_short_distinct:2d}/{M-1} | max_d={max_d:2d} | E_all/N={all_l2/N_cov:5.2f} | L3_all/N={all_l3/N_cov:6.2f}")

analyze_diffs("Opt K=4 (N=55)", P_K4, 55)
analyze_diffs("Opt K=5 (N=69)", P_K5, 69)
for K in [6, 8, 10, 12]:
    P, N_ach = greedy_prefixes[K]
    analyze_diffs(f"Greedy K={K:2d} (N={N_ach})", P, N_ach)
analyze_diffs("Sidon (N=300)", S_sidon, 300)
# Also test a larger greedy K=16 prefix up to N=1500
P16, N16 = greedy_bounded_prefix(16, N_limit=1500, seed=1601)
analyze_diffs(f"Greedy K=16 (N={N16})", P16, N16)
