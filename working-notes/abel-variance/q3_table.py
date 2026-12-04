"""問3：名指しの量を三つ（＋下の関門）の世界に当てる。
 Λ(ρ) = ∫|Σ_n r(n)ρ^{|n|}e(nθ)|dθ / sqrt(Σ_n r(n)ρ^{2|n|})   （N・同じ集合・0/1 なら恒等的に 1）
 𝔇(ρ) = Abel 重み ρ^{2|n|} での r の分散 / 平均             （定理V：N で 𝔇 ≥ (1 − m·L(ρ)/F(ρ²))²）
 厳密（有理数）なのは「有限版」の行だけ。Λ・𝔇 の値は浮動小数。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
import math, random
from fractions import Fraction as Fr
from pos import *

def finite_exact(r, M, sizeA):   # 有限（巡回）版：Σ_x (r(x) − μ)² ≥ (M/(M−1))(|A| − |A|²/M)²。r は長さ M の和で Σr = |A|²
    mu = Fr(sizeA * sizeA, M)
    lhs = sum((Fr(v) - mu) ** 2 for v in r)
    rhs = Fr(M, M - 1) * (Fr(sizeA) - Fr(sizeA * sizeA, M)) ** 2
    return lhs, rhs, lhs >= rhs
def row(name, coef, rho, lo, hi, note=""):
    S1, m, V = abel_stats(coef, rho, lo, hi)
    l1 = L1_abel({n: c for n, c in coef.items() if lo <= n <= hi}, rho)
    lam = l1 / math.sqrt(S1)
    print(f"| {name} | {1/(1-rho):.0f} | {l1:.3f} | {math.sqrt(S1):.3f} | {lam:.3f} | {m:.3f} | {V:.3f} | {V/m:.3f} | {note} |")
    return lam, V / m

print("### 表A　Λ と 𝔇（数値）。T = 1/(1−ρ)")
print("| 世界・例 | T | ∫|R_ρ| | √R(ρ²) | Λ | 窓内で再正規化した平均 m | 窓内の分散 V | 𝔇=V/m | 注 |")
print("|---|---|---|---|---|---|---|---|---|")
# --- N、同じ集合：難例（有限の接頭辞。r は接頭辞自身の表示数、指数は [0,2N]）
for name, A, N, Kk in K.hard_instances():
    d = rep(A)
    rho = 1 - 5 / N if N >= 45 else 1 - 1 / N
    row("N: " + name, d, rho, 0, 2 * N, f"ρ^N={rho**N:.3f}")
for name, A, N, Kk in K.toy_class_examples():
    d = rep(A); row("N（玩具）: " + name, d, 1 - 1 / 128, 0, 2 * N)
# --- N、同じ集合：大きい例（乱択の薄い集合、P(a∈A)=min(1,c/√a)）
rnd = random.Random(20261204); X = 30000
Ar = [a for a in range(X + 1) if a == 0 or rnd.random() < min(1.0, 1.1 / math.sqrt(a))]
dr = rep(Ar)
for T in (128, 512, 2048): row(f"N: 乱択の薄い集合 |A|={len(Ar)}, X={X}", dr, 1 - 1 / T, 0, 2 * X, f"ρ^X={(1-1/T)**X:.1e}")
# --- a+2b（Moser）：r ≡ 1（溢れなし）
for T in (8, 128, 2048):
    N = 4 ** 7; row("a+2b: Moser（r≡1、[0,4^7)）", {n: 1 for n in range(N)}, 1 - 1 / T, 0, N - 1, f"ρ^N={(1-1/T)**N:.1e}")
# --- Z の一意表現の基底：公開例の例（窓 [-30,30]）と理想形（|n|≤X で r=2、r(0)=1）
Z = K.z_unique_basis(30); dz = rep(Z)
print("  <!-- Z example: [-30,30] での順序つき r の値:", sorted(set(dz.get(n, 0) for n in range(-30, 31))), "r≠2 の n:", [n for n in range(-30, 31) if dz.get(n, 0) != 2], "-->")
row("Z: 公開例の一意基底（窓 [-30,30]、両側 Abel）", dz, 1 - 1 / 5, -30, 30, f"ρ^30={(0.8)**30:.1e}")
for T in (8, 128, 2048):
    Xz = 8000; ideal = {n: 2 for n in range(-Xz, Xz + 1)}; ideal[0] = 1
    row("Z: 一意基底の理想形（r=2, r(0)=1）", ideal, 1 - 1 / T, -Xz, Xz, f"ρ^X={(1-1/T)**Xz:.1e}")
# --- 分数の重み
w = K.frac_weights(4000); dw = {n: K.r_w(w, n) for n in range(0, 4001)}
for T in (8, 128): row("重み: w=C(2j,j)/4^j（r_w、n≤4000）", dw, 1 - 1 / T, 0, 4000, f"max r_w={max(dw.values()):.3f}")
print()
print("### 表B　有限版の不等式（厳密、有理数）：Σ_x (r(x)−μ)² ≥ (M/(M−1))(|A|−|A|²/M)²")
print("| 世界・例 | M | |A| | 左辺 | 右辺 | 成立 | 𝔇_fin = 分散/平均 |")
print("|---|---|---|---|---|---|---|")
def frow(name, r, M, sA):
    lhs, rhs, ok = finite_exact(r, M, sA)
    mu = Fr(sA * sA, M)
    print(f"| {name} | {M} | {sA} | {float(lhs):.3f} | {float(rhs):.3f} | {ok} | {float(lhs / M / mu):.3f} |")
for name, A, N, Kk in list(K.hard_instances()) + list(K.toy_class_examples()):
    d = rep(A); M = 2 * N + 1; frow("N: " + name + "（指数 [0,2N]）", [d.get(n, 0) for n in range(M)], M, len(A))
for kind, name, Xw in K.gate_worlds():
    if kind == "Zm":
        m, A = Xw; r = [0] * m
        for a in A:
            for b in A: r[(a + b) % m] += 1
        frow(name, r, m, len(A))
# a+2b は「同じ集合の和」ではないので有限版の右辺を |M|·… の形では書けない。r≡1 で左辺 0
print("| a+2b: Moser [0,4^6)（r≡1、溢れなし） | 4096 | 64 | 0 | — | 左辺が 0 | 0 |")
print("| A+B: Ev+Od [0,4^6)（r≡1、溢れなし） | 4096 | 64,64 | 0 | — | 左辺が 0 | 0 |")
print()
print("### 表C　難例の窓 [ceil(N/4),N]だけでの r の度数と分散/平均（厳密な数え上げ、比は浮動小数）")
for name, A, N, Kk in K.hard_instances():
    d = rep(A); vals = [d.get(n, 0) for n in range((N + 3) // 4, N + 1)]
    mu = sum(vals) / len(vals); var = sum((v - mu) ** 2 for v in vals) / len(vals)
    hist = {v: vals.count(v) for v in sorted(set(vals))}
    print(f"- {name}: n∈[N/4,N] の r の度数 {hist}, 平均 {mu:.3f}, 分散 {var:.3f}, 分散/平均 {var/mu:.3f}")
