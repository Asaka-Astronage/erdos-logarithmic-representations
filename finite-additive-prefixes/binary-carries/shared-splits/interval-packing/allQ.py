"""公開例の例で、Q を全ての整数に広げたときの max ν（標的は 2 の冪 t<Q、Q+t≤N）。補題D（差の判定）の検算つき。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import bases as et_kit
import cuts
inst = list(et_kit.hard_instances()) + list(et_kit.toy_class_examples())
for name, A, N, K in inst:
    S = set(A); best = (0,); hist = {}; nchk = 0
    for Q in range(2, N):
        E = [2 ** e for e in range(20) if 2 ** e < Q and Q + 2 ** e <= N]
        if not E: continue
        raw = [cuts.U_mask(A, Q, t) for t in E]
        # 補題D：U_t∩U_t'=∅ ⇔ 表示 (x,y),(x',y') で -t ≤ x'-x ≤ t' となる組が無い
        for i, t in enumerate(E):
            for k in range(i + 1, len(E)):
                t2 = E[k]
                close = any(-t <= x2 - x <= t2 for x in A if (Q + t - x) in S for x2 in A if (Q + t2 - x2) in S)
                assert close == (raw[i] & raw[k] != 0); nchk += 1
        fm = [cuts.fold(m, Q) for m in raw]
        nu, mt = cuts.nu_exact(fm); tau, hs = cuts.tau_exact(fm, Q // 2 + 1)
        assert nu <= tau
        hist[(nu, tau)] = hist.get((nu, tau), 0) + 1
        if (nu, tau) > best[:2] or best == (0,): best = (nu, tau, Q, len(E), [E[i] for i in mt])
    print(f"{name}: max (ν,τ)={best[:2]} at Q={best[2]} (|E|={best[3]}, 素な標的 {best[4]}); (ν,τ) の度数={dict(sorted(hist.items()))}; 補題D の検算 {nchk} 組")
