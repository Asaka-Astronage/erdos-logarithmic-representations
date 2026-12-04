"""問4：定理V（接頭辞の形）の検算と、そこから出る明示的な上界（K=4,5）。浮動小数の評価。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
import math
from pos import *
print("== L(ρ) = ∫|1−ρe(θ)|^{-1}dθ と紙の上界 (1+ln(2√ρ/(1−ρ)))/(2√ρ) ==")
for T in (2, 8, 64, 512, 4096):
    rho = 1 - 1 / T; print(f" T={T}: L={Lrho(rho, 1 << 18 if T > 512 else 1 << 16):.4f} ≤ {Lbound(rho):.4f}")
print("== 不等式 (III)：F(ρ²) ≤ C(1+ρ^{N+1})L(ρ) + ‖E‖₂ + ‖O‖₂ を難例で（C=3、および C=窓の平均）==")
for name, A, N, Kk in list(K.hard_instances()) + list(K.toy_class_examples()):
    d = rep(A)
    for T in (N / 5, N / 2):
        rho = 1 - 1 / T
        if not 0 < rho < 1: continue
        x = sum(rho ** (2 * a) for a in A)
        O2 = math.sqrt(sum(d.get(n, 0) ** 2 * rho ** (2 * n) for n in range(N + 1, 2 * N + 1)))
        W = sum(rho ** (2 * n) for n in range(N + 1)); mwin = sum(d.get(n, 0) * rho ** (2 * n) for n in range(N + 1)) / W
        outs = []
        for C in (3, mwin):
            E2 = math.sqrt(sum((d.get(n, 0) - C) ** 2 * rho ** (2 * n) for n in range(N + 1)))
            rhs = C * (1 + rho ** (N + 1)) * Lrho(rho) + E2 + O2
            assert x <= rhs + 1e-9
            outs.append(f"C={C:.2f}: 右辺 {rhs:.2f}（模型 {C*(1+rho**(N+1))*Lrho(rho):.2f}＋ずれ {E2:.2f}＋溢れ {O2:.2f}）")
        print(f" {name}, T={T:.0f}: F(ρ²)={x:.2f} ≤ " + " / ".join(outs))
print("== K=4,5 の接頭辞が存在しえない N（紙の不等式の数値評価）==")
def contradiction(N, rho, Kk):
    S = (1 - rho ** (2 * N + 2)) / (1 - rho * rho)
    x0 = (-1 + math.sqrt(1 + 8 * S)) / 2
    if S + 3 * x0 <= 9 / 4: return False
    B = 3 * (1 + rho ** (N + 1)) * Lbound(rho) + Kk * rho ** (N + 1) / math.sqrt(1 - rho * rho)
    return x0 - math.sqrt(S + 3 * x0) > B
for Kk in (4, 5):
    lo, hi = 10, 10 ** 8
    def works(N):
        return any(contradiction(N, 1 - 1 / T, Kk) for T in [N / c for c in (2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30)])
    assert works(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if works(mid): hi = mid
        else: lo = mid
    best = [(c, contradiction(hi, 1 - c / hi, Kk)) for c in (2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30)]
    print(f" K={Kk}: N ≥ {hi} で端点の浮動小数評価が正（候補を探す二分法。使った ρ=1−c/N の c: {[c for c, ok in best if ok]}）。既知の値は N_1({Kk}) = {K.N1_WITNESS[Kk][0]}")
print("== 漸近の帰結：r∈{2,4,…,K}（密度1で偶数）で 分散 ≥ 平均 が可能な平均 m の範囲 ==")
for Kk in (4, 6, 8, 10):
    ms = [m / 1000 for m in range(2000, Kk * 1000 + 1) if (Kk - m / 1000) * (m / 1000 - 2) >= m / 1000]
    print(f" K={Kk}: (K−m)(m−2) ≥ m ⇔ m ∈", (f"[{ms[0]:.3f},{ms[-1]:.3f}]" if ms else "空（矛盾）"))
