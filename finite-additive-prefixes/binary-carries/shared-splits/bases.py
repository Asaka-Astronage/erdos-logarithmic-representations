"""Explicit finite additive bases, representation counts and digit operations."""
from math import comb
def r(A, n):
    s = set(A); return sum(1 for a in A if (n - a) in s)          # 順序つき表現数
def rmax(A):
    s = sorted(A); return max(r(s, m) for m in range(0, 2 * max(s) + 1))
def covers(A, N, start=1):
    s = set(A); return all(any((n - a) in s for a in s if a <= n) for n in range(start, N + 1))

# 上の段：本番の難しい実例（[1,N] を覆い、全ての和で r ≤ K。N_1(K) の極値の証人は一意、SAT＋LRAT で確定）
N1_WITNESS = {
    2: (4, [0, 1, 3]),
    3: (10, [0, 1, 2, 5, 8]),
    4: (45, [0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40]),
    5: (59, [0, 1, 2, 3, 5, 6, 11, 14, 18, 24, 31, 38, 45, 52]),
}
def chen_basis(X):   # Chen の偶数桁・奇数桁の基底。n = (偶数桁) + (奇数桁) で桁上がり 0 ⇒ 2-bounded（玩具の類に入る例。本番の難例ではない）
    ev = [n for n in range(X + 1) if all(((n >> i) & 1) == 0 for i in range(1, 40, 2))]
    od = [n for n in range(X + 1) if all(((n >> i) & 1) == 0 for i in range(0, 40, 2))]
    return sorted(set(ev) | set(od))
def greedy_basis(X, K):  # 注意：r ≤ K を守れないことが多く（X=3000 で数百回）、難例には使わない。小さい順に覆えない n を足す貪欲。r ≤ K を守れる候補 c（n−c ∈ A∪{c}）のうち最小の c を足す。守れなければ n を足し、守れなかった回数を返す
    A = [0, 1]; S = set(A); R = {}
    for a in A:
        for b in A: R[a + b] = R.get(a + b, 0) + 1
    fails = 0
    def add(c):
        for a in list(S): R[a + c] = R.get(a + c, 0) + 2
        R[2 * c] = R.get(2 * c, 0) + 1; S.add(c); A.append(c)
    def ok(c): return all(R.get(a + c, 0) + 2 <= K for a in S) and R.get(2 * c, 0) + 1 <= K
    for n in range(2, X + 1):
        if R.get(n, 0) >= 1: continue
        for c in range((n + 1) // 2, n + 1):
            if (n - c) in S or n - c == c:
                if ok(c): add(c); break
        else: fails += 1; add(n)
    return sorted(A), fails
def carry_len(x, y):     # x + y の最長の桁上がりの連なりの長さ（2進）
    best = cur = 0; c = 0; i = 0
    while (x >> i) or (y >> i) or c:
        b = ((x >> i) & 1) + ((y >> i) & 1) + c
        c = 1 if b >= 2 else 0
        cur = cur + 1 if c else 0; best = max(best, cur); i += 1
    return best
def carry_profile(A, n):  # n の全ての表示 n=x+y（x≤y）について (最長の桁上がりの連なり, |S(x)∪S(y)| − |S(n)|) の最小
    s = set(A); reps = [(x, n - x) for x in A if x <= n - x and (n - x) in s]
    if not reps: return None
    return min(carry_len(x, y) for x, y in reps), min(bin(x | y).count("1") - bin(n).count("1") for x, y in reps)
def hard_instances():    # 上の段：本番の難しい実例（d-bounded とは限らない）
    for K, (N, A) in N1_WITNESS.items(): yield f"N_1({K})={N} の証人（一意）", A, N, K
    # 長い接頭辞（r ≤ K で [1,N] を覆う集合、Kissat の証人を直接計数。極値ではない）
    yield "r≤6 の接頭辞 N=200（SAT の一解）", [0, 1, 3, 5, 6, 7, 11, 13, 15, 22, 26, 27, 29, 40, 50, 59, 65, 70, 81, 82, 98, 101, 115, 116, 133, 143, 150, 167, 184, 188], 200, 6
    yield "r≤8 の接頭辞 N=400（SAT の一解）", [0, 1, 2, 5, 8, 9, 10, 12, 14, 16, 18, 25, 27, 30, 35, 36, 38, 44, 48, 57, 71, 75, 82, 97, 103, 106, 108, 120, 137, 139, 157, 161, 171, 185, 188, 197, 225, 226, 248, 263, 279, 302, 305, 317, 334, 348, 365, 384, 388], 400, 8
def toy_class_examples():  # 玩具の類（2-bounded）の例：ここで真でも本番の証拠にはならない
    yield "Chen の基底 [0,1024]（2-bounded、r 非有界）", chen_basis(1024), 1024, None

# 下の段：緩い世界（ここで通る論法は ET を示せない）
def frac_weights(N):     # w_{2j}=w_{2j+1}=C(2j,j)/4^j：被覆 ρ_w(n) ≥ 1、r_w ≤ 9/4（E2 命題3、ChatGPT 査読で成立）
    return [comb(2 * (a // 2), a // 2) / 4 ** (a // 2) for a in range(N + 1)]
def r_w(w, n):          # 集合の r の重み版：非対角は w_a w_b、対角は 0/1 の c²=c に合わせて線形 w_{n/2}（E2 の定義）
    full = sum(w[a] * w[n - a] for a in range(0, n + 1) if a < len(w) and n - a < len(w))
    if n % 2 == 0 and n // 2 < len(w): full += w[n // 2] - w[n // 2] ** 2
    return full
def rho_w(w, n):        # 非順序の被覆量（対角は線形）
    s = sum(w[a] * w[n - a] for a in range(0, (n + 1) // 2) if n - a < len(w))
    if n % 2 == 0 and n // 2 < len(w): s += w[n // 2]
    return s
def moser_a2b(X):        # a+2b の一意表現の基底（4進で桁が 0,1 の数）：n = a + 2b が一意
    return [n for n in range(X + 1) if all(((n >> (2 * i + 1)) & 1) == 0 for i in range(20))]
def z_unique_basis(L):   # Z の一意表現の基底（Nathanson の貪欲の小さい版）：[-L,L] を r=1（非順序）で覆う
    A = [0]; s = {0}
    def sums(A): return {a + b for i, a in enumerate(A) for b in A[i:]}
    for n in sorted(range(-L, L + 1), key=abs):
        if n in sums(A): continue
        big = 10 * (max(abs(x) for x in A) + abs(n) + 1)
        A += [big + n, -big]
    return A
def zm_basis(m, seed=0, tries=200):  # Z/m の小さい基底を乱択の貪欲で探す（Haddad–Helou・Chen 2008：巡回群では表現数が有界な基底がある）
    import random
    best = None
    for t in range(tries):
        rnd = random.Random(seed * 1000 + t); A = {0}
        while True:
            cov = {(a + b) % m for a in A for b in A}
            miss = [x for x in range(m) if x not in cov]
            if not miss: break
            x = rnd.choice(miss); A.add(rnd.choice([x, (x - rnd.choice(sorted(A))) % m]))
        r = max(sum(1 for a in A for b in A if (a + b) % m == x) for x in range(m))
        if best is None or r < best[0]: best = (r, sorted(A))
    return best
def gate_worlds():  # 下の段：緩い世界。型ごとに分ける（kind, 名前, 中身）
    yield "weights", "分数の重み（N=200）", frac_weights(200)            # r_w(w,n)・rho_w(w,n) で測る
    yield "N_a2b", "a+2b の世界（Moser 型、[0,4096]）", moser_a2b(4096)  # n = a + 2b の表示数で測る
    yield "Z", "Z の一意表現の基底（[-30,30] を覆う）", z_unique_basis(30)  # 負の数を含む。rmax は使わない
    for m in (31, 64):
        r, A = zm_basis(m); yield "Zm", f"Z/{m} の基底（乱択、最大 r={r}）", (m, A)
