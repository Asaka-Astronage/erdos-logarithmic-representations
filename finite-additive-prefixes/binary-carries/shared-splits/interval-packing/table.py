"""問3：公開例の例で τ・ν・τ*・Δ/|E| を E_pow と E_int(L) について表にする。整数・有理数のみ。
   python3 -B table.py > table_out.txt"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys, math
import bases as et_kit
import cuts
from fractions import Fraction

def targets(Q, N):
    out = {}
    out["pow"] = [2 ** e for e in range(0, 40) if 2 ** e < Q and Q + 2 ** e <= N]
    for lab, L in (("int√Q", math.isqrt(Q)), ("intQ/4", Q // 4), ("intQ/2", Q // 2)):
        L2 = min(L, N - Q)
        out[lab + ("" if L2 == L else "(切詰)")] = list(range(1, L2 + 1))
    return out

inst = [(n, A, N, K) for n, A, N, K in et_kit.hard_instances()] + [(n, A, N, K) for n, A, N, K in et_kit.toy_class_examples()]
print("例 | K(max r) | Q | 標的 | |E| | τ | ν | τ* | Δ | Δ/|E| | 区間数max(折畳前/後) | 先行の計数下界 L²/(8(Q+1)) | 改良下界 L(L+3)/(Q+3L+2) | 串刺し | 素な標的")
for name, A, N, K in inst:
    R = et_kit.rmax(A)
    Q = 2
    while Q < N:
        for lab, E in targets(Q, N).items():
            if not E: continue
            m = cuts.measures(A, Q, E)
            if m is None: print(name, Q, lab, "覆えない標的あり"); continue
            assert m["nu"] <= m["taustar"] <= m["tau"]
            assert m["comp"] <= R and m["compf"] <= (R + 1) // 2      # 問1 の検算
            d2 = ((R + 1) // 2)
            assert m["tau"] <= d2 * m["taustar"] and m["taustar"] <= 2 * d2 * m["nu"]   # 問2 の検算
            L = len(E)
            if lab.startswith("int"):
                nb = Fraction(L * L, 8 * (Q + 1)); ib = Fraction(L * (L + 3), Q + 3 * L + 2)
                assert m["delta"] >= nb and m["delta"] >= ib
                nbs, ibs = str(nb), str(ib)
            else: nbs = ibs = "-"
            print(f"{name} | {R} | {Q} | {lab} | {len(E)} | {m['tau']} | {m['nu']} | {m['taustar']} | {m['delta']} | {Fraction(m['delta'], len(E))} | {m['comp']}/{m['compf']} | {nbs} | {ibs} | {m['hit']} | {m['match']}")
        Q *= 2
