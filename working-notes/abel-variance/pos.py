"""共通の部品（標準ライブラリだけ）。名指しの量：Abel 版の L1 比 Λ と分散指数 𝔇。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
import sys, math, cmath
import bases as K

def fft(v):                         # 長さ 2^k の反復 FFT
    n = len(v); a = list(v); j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit: j ^= bit; bit >>= 1
        j ^= bit
        if i < j: a[i], a[j] = a[j], a[i]
    L = 2
    while L <= n:
        w = [cmath.exp(-2j * cmath.pi * k / L) for k in range(L // 2)]
        for s in range(0, n, L):
            for k in range(L // 2):
                u = a[s + k]; t = a[s + k + L // 2] * w[k]
                a[s + k] = u + t; a[s + k + L // 2] = u - t
        L <<= 1
    return a
def rep(A, B=None, c=1):           # 順序つきの表示数 r(n) = #{(a,b)∈A×B : a + c·b = n}
    B = A if B is None else B
    d = {}
    for a in A:
        for b in B: d[a + c * b] = d.get(a + c * b, 0) + 1
    return d
def L1_abel(coef, rho, M=None):  # ∫_0^1 |Σ_n coef[n] ρ^{|n|} e(nθ)| dθ（数値、M 点の平均。台は (-M/2, M/2) に入ること）
    span = max(abs(n) for n in coef) + 1
    if M is None:
        M = 1 << 15
        while M < 4 * span: M <<= 1
    assert M >= 2 * span + 1
    v = [0j] * M
    for n, c in coef.items():
        w = c * rho ** abs(n)
        if w != 0: v[n % M] += w
    return sum(abs(x) for x in fft(v)) / M
def abel_stats(coef, rho, lo, hi):   # Abel 重み ρ^{2|n|} での r の和・平均・分散（指数集合は [lo,hi]）
    W = S1 = 0.0
    for n in range(lo, hi + 1):
        w = rho ** (2 * abs(n)); W += w; S1 += coef.get(n, 0) * w
    m = S1 / W
    V = sum((coef.get(n, 0) - m) ** 2 * rho ** (2 * abs(n)) for n in range(lo, hi + 1)) / W
    return S1, m, V
def Lrho(rho, M=1 << 16):          # ∫ |1 - ρ e(θ)|^{-1} dθ（数値、中点則）
    return sum(1 / abs(1 - rho * cmath.exp(2j * cmath.pi * (k + 0.5) / M)) for k in range(M)) / M
def Lbound(rho):
    assert 0 < rho < 1
    if rho < 3 - 2 * math.sqrt(2): return 1 / (1-rho)
    return 1 / (2 * math.sqrt(rho)) * (1 + math.log(2 * math.sqrt(rho) / (1 - rho)))
