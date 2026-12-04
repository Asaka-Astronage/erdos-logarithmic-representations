"""下の段：緩い世界で「r 有界 ⇒ ν 有界」「U_t は r 個以下の区間」「密な標的の補題」がどうなるか。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import bases as et_kit
import cuts
from fractions import Fraction
# 1) a+2b の世界：Q+t = a + 2b（a,b∈M、一意）。切断 s：a = s+u, 2b = Q-s+v, u+v=t → s∈[a-t,a]∩[0,Q]
M = et_kit.moser_a2b(1 << 14); SM = set(M)
def U_a2b(Q, t):
    n = Q + t; m = 0; cnt = 0
    for b in M:
        if 2 * b > n: break
        a = n - 2 * b
        if a in SM:
            cnt += 1; lo, hi = max(0, a - t), min(a, Q)
            if lo <= hi: m |= ((1 << (hi - lo + 1)) - 1) << lo
    return m, cnt
best = {}
for Q in range(2, 4097):
    E = [2 ** e for e in range(20) if 2 ** e < Q]
    ms = []
    for t in E:
        m, c = U_a2b(Q, t); assert c == 1; ms.append(m)
    nz = [m for m in ms if m]
    nu, mt = cuts.nu_exact(nz)
    j = Q.bit_length()
    if nu > best.get(j, (0,))[0]: best[j] = (nu, Q, len(E), sum(1 for m in ms if m == 0))
print("a+2b（Moser、表示数 1）：Q のビット長ごとの max ν_pow（空の U_t は除く）: (ν, Q, |E|, 空の個数)")
for j in sorted(best): print("  bits", j, best[j])
# 同じ世界で、密な標的の補題
for Q in (64, 256, 1024):
    for L in (Q // 4, Q // 2):
        ms = [U_a2b(Q, t)[0] for t in range(1, L + 1)]
        d = cuts.delta(ms, Q + 1)
        print(f"  a+2b 密な標的 Q={Q} L={L}: Δ={d}, L²/(8(Q+1))={Fraction(L*L, 8*(Q+1))}, 空の U_t の個数={sum(1 for m in ms if m==0)}")
# 2) 分数の重みの世界：台は全ての非負整数。U_t = [0,Q] 全部。
print("分数の重み：台＝全ての a ≥ 0 なので U_t=[0,Q]、τ=ν=1（r_w ≤ 9/4 のまま）")
# 3) Z の一意表現の基底：切断を非負に限ると U_t が空。s∈Z に広げると
Z = et_kit.z_unique_basis(30); SZ = set(Z)
print("Z の基底：元", sorted(Z)[:6], "…", len(Z), "個")
for Q in (4, 8, 16):
    E = [2 ** e for e in range(6) if 2 ** e < Q and Q + 2 ** e <= 30]
    iv = {}
    for t in E:
        iv[t] = [(x - t, x) for x in Z if (Q + t - x) in SZ]
    emp = [t for t in E if not any(hi >= 0 and lo <= Q for lo, hi in iv[t])]
    dis = all(not (a[0] <= b[1] and b[0] <= a[1]) for i, t in enumerate(E) for t2 in E[i + 1:] for a in iv[t] for b in iv[t2])
    print(f"  Q={Q} E={E}: 非負の切断 [0,Q] が無い標的={emp}; s∈Z に広げた区間の数={[len(iv[t]) for t in E]}、全て互いに素か={dis}（素なら ν=|E|={len(E)}）")
# 4) Z/m：通常の和で覆えない標的があり U_t が空になる
for kind, name, X in et_kit.gate_worlds():
    if kind == "Zm":
        m, A = X
        for Q in (8, 16):
            E = [2 ** e for e in range(6) if 2 ** e < Q and Q + 2 ** e < m]
            emp = [t for t in E if cuts.U_mask(A, Q, t) == 0]
            print(f"  {name} Q={Q}: 通常の和での U_t が空の標的={emp}")
