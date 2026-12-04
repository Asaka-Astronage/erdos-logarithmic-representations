"""step2 ET：許容切断集合 U_t、串刺し数 τ、マッチング数 ν、分数串刺し数 τ*（有理数の厳密な単体法）、最大被覆 Δ。
全て整数・有理数。標準ライブラリのみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fractions import Fraction
import sys
sys.setrecursionlimit(10000)

def U_mask(A, Q, t):
    """U_t = { s∈[0,Q] : ∃u+v=t, u,v≥0, s+u∈A, Q-s+v∈A } をビット集合（bit s）で返す。定義どおりの全列挙。"""
    S = set(A); m = 0
    for s in range(Q + 1):
        for u in range(t + 1):
            if (s + u) in S and (Q - s + t - u) in S:
                m |= 1 << s; break
    return m

def U_intervals(A, Q, t):
    """順序つき表示 x+y=Q+t ごとの区間 [x-t,x]∩[0,Q] の一覧（別経路）。"""
    S = set(A); out = []
    for x in sorted(S):
        if x <= Q + t and (Q + t - x) in S:
            lo, hi = max(0, x - t), min(x, Q)
            out.append((lo, hi))
    return out

def mask_from_intervals(iv):
    m = 0
    for lo, hi in iv: m |= ((1 << (hi - lo + 1)) - 1) << lo
    return m

def n_components(mask):
    """ビット集合の極大な連続区間の個数"""
    return bin(mask & ~(mask << 1)).count("1")

def fold(mask, Q):
    """s ↦ min(s,Q-s) で [0,⌊Q/2⌋] に折り畳む"""
    h = Q // 2; out = 0
    for s in range(Q + 1):
        if (mask >> s) & 1: out |= 1 << min(s, Q - s)
    return out

def patterns(masks, npts):
    """点 s ごとの「s を含む標的の集合」（標的の添字のビット集合）。極大なものだけ残す。戻り値：[(pattern, 代表点)]"""
    pat = {}
    for s in range(npts):
        p = 0
        for i, m in enumerate(masks):
            if (m >> s) & 1: p |= 1 << i
        if p and p not in pat: pat[p] = s
    ps = sorted(pat, key=lambda p: -bin(p).count("1"))
    keep = []
    for p in ps:
        if not any((p & q) == p for q in keep): keep.append(p)
    return [(p, pat[p]) for p in keep]

def tau_exact(masks, npts):
    """最小の串刺し（hitting set）の大きさと一つの解。分枝限定（未被覆の標的のうち候補の少ないものを分岐）。空の U があれば None。"""
    n = len(masks)
    if n == 0: return 0, []
    if any(m == 0 for m in masks): return None, None
    P = patterns(masks, npts)
    full = (1 << n) - 1
    by_t = [[k for k, (p, s) in enumerate(P) if (p >> i) & 1] for i in range(n)]
    maxcov = max(bin(p).count("1") for p, s in P)
    best = [n + 1, None]
    def rec(cov, chosen):
        if cov == full:
            if len(chosen) < best[0]: best[0] = len(chosen); best[1] = list(chosen)
            return
        rem = n - bin(cov).count("1")
        if len(chosen) + -(-rem // maxcov) >= best[0]: return
        # 分岐する標的：未被覆で候補が最少
        bi = None; bc = None
        for i in range(n):
            if not (cov >> i) & 1:
                if bc is None or len(by_t[i]) < bc: bi, bc = i, len(by_t[i])
        cands = sorted(by_t[bi], key=lambda k: -bin(P[k][0] & ~cov).count("1"))
        for k in cands:
            chosen.append(k); rec(cov | P[k][0], chosen); chosen.pop()
    rec(0, [])
    return best[0], [P[k][1] for k in best[1]]

def nu_exact(masks):
    """互いに素な U の最大個数（交差グラフの最大独立集合）と一つの解（添字）。"""
    n = len(masks)
    adj = [0] * n   # 素な相手
    for i in range(n):
        for j in range(n):
            if i != j and masks[i] & masks[j] == 0: adj[i] |= 1 << j
    best = [0, []]
    def rec(cand, chosen):
        if len(chosen) > best[0]: best[0] = len(chosen); best[1] = list(chosen)
        if len(chosen) + bin(cand).count("1") <= best[0]: return
        while cand:
            if len(chosen) + bin(cand).count("1") <= best[0]: return
            i = cand.bit_length() - 1
            cand &= ~(1 << i)
            chosen.append(i); rec(cand & adj[i], chosen); chosen.pop()
    rec((1 << n) - 1, [])
    return best[0], sorted(best[1])

def delta(masks, npts):
    """一つの切断が覆う標的の最大数"""
    P = patterns(masks, npts)
    return max(bin(p).count("1") for p, s in P) if P else 0

def tau_star(masks, npts):
    """分数串刺し数 τ* = ν*（LP 双対）。双対 max Σf_t, 各点 s で Σ_{t∋s} f_t ≤ 1 を Fraction の単体法（Bland）で解き、
    主・双対の両方の実行可能性と目的値の一致を有理数で検算して返す。"""
    n = len(masks)
    if n == 0: return Fraction(0)
    # 標的の縮約：U_t ⊇ U_t' なら t の制約は t' から従う（被覆 LP で冗長）。同じ集合は一つに。
    idx = sorted(range(n), key=lambda i: bin(masks[i]).count("1"))
    keep = []
    for i in idx:
        if not any((masks[k] & masks[i]) == masks[k] for k in keep): keep.append(i)
    sub = [masks[i] for i in keep]
    P = [p for p, s in patterns(sub, npts)]
    m, nn = len(P), len(sub)
    # tableau：行 = 点、列 = 標的 + スラック
    T = [[Fraction(1 if (P[r] >> c) & 1 else 0) for c in range(nn)] + [Fraction(int(r == k)) for k in range(m)] + [Fraction(1)] for r in range(m)]
    z = [Fraction(-1)] * nn + [Fraction(0)] * m + [Fraction(0)]
    basis = [nn + r for r in range(m)]
    while True:
        col = next((c for c in range(nn + m) if z[c] < 0), None)
        if col is None: break
        row = None; br = None
        for r in range(m):
            if T[r][col] > 0:
                q = T[r][-1] / T[r][col]
                if br is None or q < br or (q == br and basis[r] < basis[row]): br, row = q, r
        assert row is not None
        pv = T[row][col]; T[row] = [v / pv for v in T[row]]
        for r in range(m):
            if r != row and T[r][col] != 0:
                f = T[r][col]; T[r] = [a - f * b for a, b in zip(T[r], T[row])]
        f = z[col]; z = [a - f * b for a, b in zip(z, T[row])]
        basis[row] = col
    val = z[-1]
    f = [Fraction(0)] * nn
    for r in range(m):
        if basis[r] < nn: f[basis[r]] = T[r][-1]
    w = [z[nn + r] for r in range(m)]   # 点の重み（主問題の解）
    # 検算（縮約後の系で）
    assert all(x >= 0 for x in f) and all(x >= 0 for x in w)
    assert all(sum(f[c] for c in range(nn) if (P[r] >> c) & 1) <= 1 for r in range(m))
    assert all(sum(w[r] for r in range(m) if (P[r] >> c) & 1) >= 1 for c in range(nn))
    assert sum(f) == val == sum(w)
    return val

def measures(A, Q, E):
    """標的の集合 E について (τ, 串刺し, ν, 素な標的, τ*, Δ, 区間数の最大（折り畳み前）, 同（折り畳み後）)"""
    raw = [U_mask(A, Q, t) for t in E]
    for t, mk in zip(E, raw):
        assert mk == mask_from_intervals(U_intervals(A, Q, t)), "二経路の不一致"
        # 対称性 s ↦ Q-s
        assert all(((mk >> s) & 1) == ((mk >> (Q - s)) & 1) for s in range(Q + 1))
    fm = [fold(mk, Q) for mk in raw]
    npts = Q // 2 + 1
    tau, hs = tau_exact(fm, npts)
    if tau is None: return None
    nu, mt = nu_exact(fm)
    ts = tau_star(fm, npts)
    return dict(tau=tau, hit=hs, nu=nu, match=[E[i] for i in mt], taustar=ts, delta=delta(fm, npts),
                comp=max(n_components(mk) for mk in raw), compf=max(n_components(mk) for mk in fm))
