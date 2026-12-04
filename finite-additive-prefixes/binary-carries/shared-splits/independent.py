"""A second implementation of cut covers, together with a numerical shell-convolution check."""
import sys, random
from itertools import combinations, product
from pathlib import Path
sys.dont_write_bytecode = True
import bases as kit
import numpy as np

def w(n): return bin(n).count("1")

# ---- 1. 補題1：A に依らない全数検査（j<=11、全 F、全 t<D、全順序対） ----
def lemma1(jmax=11):
    cnt = 0
    for j in range(jmax + 1):
        Q = 1 << j
        for F in range(j + 1):
            D = Q >> F
            for t in range(D):
                n = Q + t
                for x in range(n + 1):
                    y = n - x
                    if w(x | y) > F: continue
                    u, v = x % D, y % D
                    assert u + v == t, (j, F, t, x, y)
                    assert (x - u) % D == 0 and 0 <= x - u <= Q and (x - u) + (y - v) == Q
                    assert w(u | v) <= F
                    cnt += 1
    return cnt

# ---- 2. 窓幅：NS p.248 の [k-M,k] (M=1) は破れ、[k-F,k] は成り立つ ----
def windows(X=1 << 11):
    bad_M1 = None; cnt = 0
    for x in range(X):
        for y in range(x + 1):
            n = x + y; F = w(x | y); Sn = [i for i in range(n.bit_length()) if n >> i & 1]
            for i in range((x | y).bit_length()):
                if (x | y) >> i & 1:
                    assert any(e - F <= i <= e for e in Sn), (x, y)
                    if bad_M1 is None and not any(e - 1 <= i <= e for e in Sn): bad_M1 = (x, y, n)
            cnt += 1
    return cnt, bad_M1

# ---- 3. 補題2 (3)：乱択 ----
def lemma2(trials=3000):
    rnd = random.Random(1)
    for _ in range(trials):
        P = set(rnd.sample(range(40), rnd.randint(1, 10)))
        a = rnd.randint(0, 100); b = a + max(P) - min(P) + 1 + rnd.randint(0, 50)
        U = {a + p for p in P} | {b + p for p in P} | set(rnd.sample(range(300), 5))
        for z in range(0, 81):
            rP = sum(1 for u in P if z - u in P)
            rU = sum(1 for u in U if z + a + b - u in U)
            assert rU >= 2 * rP
    return trials

# ---- 4. τ：折り畳みなし、[0,Q] の全切断、部分集合の全探索 ----
def allowed(A, Q, t):
    S = set(A); out = set()
    for x in S:
        y = Q + t - x
        if y in S:
            out.update(range(max(0, x - t), min(Q, x) + 1))
    return out
def tau(A, Q, E):
    al = [allowed(A, Q, t) for t in E]
    if any(not a for a in al): return None, al
    cand = sorted(set().union(*al))
    for size in range(1, len(E) + 1):
        for c in combinations(cand, size):
            cs = set(c)
            if all(cs & a for a in al): return c, al
def carry_L(A, N):
    return max(kit.carry_profile(A, n)[0] for n in range(1, N + 1))

# ---- 5. (4) の有限版（k=2、各位置1候補） ----
def singleton(A, N):
    S = set(A); pos = [1 << i for i in range((N // 2).bit_length())]
    def ok(p, a, q, s): return (a + s) in S and (p - a + q - s) in S
    def ext(c):
        if len(c) == len(pos): return c
        q = pos[len(c)]
        for s in range(q + 1):
            if all(ok(p, a, q, s) for p, a in zip(pos, c)):
                r = ext(c + (s,))
                if r is not None: return r
        return None
    return ext(())

# ---- 6. §3 の基底 B ----
def shell(i):
    s = 1 << (i // 2); p = (2, 3, 5, 7)[i % 4]; m = 1
    while m * p <= s // 16: m *= p
    assert s / 112 < m <= s / 16
    lo = (1 << i) + s; hi = (1 << (i + 1)) - s
    first = -(-lo // m) * m
    return np.arange(first, hi + 1, m, dtype=np.int64), m, s
def basisB(top):   # 殻 20..top-1
    return np.concatenate([shell(i)[0] for i in range(20, top)])
def B_checks(top=27):
    B = basisB(top); res = {}
    # 間隔 x'-x > sqrt(x)/224  （224^2 (x'-x)^2 > x）
    d = np.diff(B).astype(object); xs = B[:-1].astype(object)
    res["spacing"] = all(224 * 224 * int(dd) * int(dd) > int(x) for dd, x in zip(d[::37], xs[::37])) and \
        bool(np.all((224.0 * np.diff(B)) ** 2 > B[:-1] * 1.0001))
    res["count_ratio"] = [round(int(np.searchsorted(B, 1 << i)) / (1 << i) ** 0.5, 2) for i in range(22, top + 1)]
    # Q の近く
    for j in range(21, top):
        Q = 1 << j; near = B[(B > Q - (1 << 20)) & (B < Q + (1 << 20))]
        assert np.min(np.abs(near - Q)) ** 2 * 4 >= Q
    # 被覆：丸めた倍精度 FFT による数値照合（上限 2^top）
    size = 1 << (top + 1); ind = np.zeros(size); ind[B] = 1
    f = np.fft.rfft(ind); conv = np.rint(np.fft.irfft(f * f, size))
    cov = conv[: 1 << top] > 0.5
    miss = np.nonzero(~cov[1 << 21:])[0] + (1 << 21)
    res["last_uncovered_below_2^top"] = int(miss.max()) if len(miss) else None
    res["log2_last_uncovered"] = round(float(np.log2(miss.max())), 3) if len(miss) else None
    res["max_r_below_2^top"] = int(conv[: 1 << top].max())
    # 小さい t での τ：許容切断集合が標的ごとに互いに素か
    Bs = set(B.tolist()); out = []
    for j in (24, 25, 26):
        Q = 1 << j
        if Q + 16 >= (1 << top): continue
        E = [1, 2, 4, 8]      # 最小間隔 m_i>=27 より小さいずれだけ
        al = []
        for t in E:
            a = set()
            for x in B[B <= Q + t].tolist():
                if (Q + t - x) in Bs: a.update(range(max(0, x - t), min(Q, x) + 1))
            al.append(a)
        disjoint = all(not (al[i] & al[k]) for i in range(len(E)) for k in range(i))
        out.append((j, [len(a) for a in al], disjoint))
    res["tau_small_t(j,|allowed|,pairwise disjoint)"] = out
    return res

# ---- 7. A_* と (4)、桁上がり ----
def astar():
    A = {0} | set(range(1, 1 << 14, 2))
    for k in (2, 3, 4):
        for I in combinations(range(1, 12), k):
            assert any((sum(s) in A) and (sum((1 << e) - si for e, si in zip(I, s)) in A)
                       for s in product((0, 1), repeat=k))
    worst = 0
    for T in range(1, 8):
        for mult in range(1, 20):
            n = mult << T
            reps = [(x, n - x) for x in A if x <= n and (n - x) in A]
            assert reps and min(kit.carry_len(x, y) for x, y in reps) >= T
            worst = max(worst, T)
    for Q in range(2, 200, 2):
        for t in range(0, 200, 2): assert 1 in A and (Q - 1 + t) in A
    return worst

if __name__ == "__main__":
    print("補題1 全数検査 件数", lemma1())
    print("窓幅 [k-F,k] 件数 / M=1 の最初の破れ (x,y,n)", windows())
    print("補題2 乱択", lemma2())
    for name, A, N, K in list(kit.hard_instances()) + list(kit.toy_class_examples()):
        rows = []
        for j in range(1, N.bit_length()):
            Q = 1 << j; E = [1 << e for e in range(j) if Q + (1 << e) <= N]
            if not E: continue
            c, al = tau(A, Q, E); rows.append((len(c), len(E), Q, c))
        best = max(rows)
        print(name, "| R", kit.rmax(A), "| L", carry_L(A, N), "| τ最大の行 (τ,標的数,Q,切断)", best,
              "| 全行の τ", [(r[2], r[0]) for r in rows], "| (4) k=2 一候補", singleton(A, N))
    A200 = list(kit.hard_instances())[4][1]
    print("N=200,Q=128 許容切断（折り畳み s<=64）t=1,4,8:",
          [sorted(s for s in allowed(A200, 128, t) if s <= 64) for t in (1, 4, 8)])
    print("A_* 検査、T の最大", astar())
    for k, v in B_checks(int(sys.argv[1]) if len(sys.argv) > 1 else 27).items(): print("B:", k, v)
