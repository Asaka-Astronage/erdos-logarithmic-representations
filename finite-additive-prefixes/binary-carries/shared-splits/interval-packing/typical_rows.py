"""命題T の検算：標的 t<t' が切断を共有する行 Q の数 ≤ Σ_{c=-t}^{t'} D(c)·D(t'-t-c)（D(c)=#{a∈A: a+c∈A}）。
   あわせて差のエネルギー Σ_{d≥1} D(d)² ≤ (K-1)|A|²/2 と、よく出る差（D(d) ≥ |A|/4）の一覧。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import bases as et_kit
import cuts
inst = list(et_kit.hard_instances()) + list(et_kit.toy_class_examples())
for name, A, N, K in inst:
    S = set(A); R = et_kit.rmax(A); n = len(A)
    D = lambda c: sum(1 for a in A if (a + c) in S)
    en = sum(D(d) ** 2 for d in range(1, max(A) + 1))
    assert sum(et_kit.r(A, m) ** 2 for m in range(2 * max(A) + 1)) == n * n + 2 * en      # Σ r² = Σ_d D(d)²
    assert 2 * en <= (R - 1) * n * n
    pop = [(d, D(d)) for d in range(1, max(A) + 1) if 4 * D(d) >= n]
    print(f"{name}: |A|={n}, max r={R}, Σ_(d≥1) D(d)²={en} ≤ (R-1)|A|²/2={(R-1)*n*n/2:g}; D(d) ≥ |A|/4 の差: {pop[:12]}{'…' if len(pop)>12 else ''}（{len(pop)} 個、上界 8(R-1)={8*(R-1)}）")
    if N < 100: continue
    T = [1, 2, 4, 8]
    rows = range(16, N - 8 + 1)
    U = {Q: [cuts.U_mask(A, Q, t) for t in T] for Q in rows}
    for i, t in enumerate(T):
        for k in range(i + 1, len(T)):
            t2 = T[k]
            share = sum(1 for Q in rows if U[Q][i] & U[Q][k])
            bound = sum(D(c) * D(t2 - t - c) for c in range(-t, t2 + 1))
            assert share <= bound
            print(f"    (t,t')=({t},{t2}): 共有する行 {share}/{len(rows)}、上界 {bound}")
    alldis = sum(1 for Q in rows if cuts.nu_exact(U[Q])[0] == len(T))
    print(f"    T={T} が全部互いに素な行: {alldis}/{len(rows)}")
