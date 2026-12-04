"""補題G' の検算：Chen の基底（偶数番の桁だけの数 Ev と奇数番の桁だけの数 Od の和集合）で、
Q_k = 4^k + 3 + Σ_{i=1}^{k-1} 2·4^i、標的 t_i = 2·4^i (1≤i≤k-2) の U_t は互いに素、各標的の順序つき表示は 2 個。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import bases as et_kit
import cuts
for k in range(3, 9):
    Q = 4 ** k + 3 + sum(2 * 4 ** i for i in range(1, k))
    A = et_kit.chen_basis(2 * Q + 2); S = set(A)
    E = (4 ** k + 1); O = Q - E
    ivs = {}
    for i in range(1, k - 1):
        t = 2 * 4 ** i
        reps = [(x, Q + t - x) for x in A if x <= Q + t and (Q + t - x) in S]
        assert sorted(reps) == sorted([(E + 4 ** (i + 1), O - t), (O - t, E + 4 ** (i + 1))]), (k, i, reps)
        ivs[t] = [(max(0, x - t), min(x, Q)) for x, y in reps]
    ts = sorted(ivs)
    assert all(a[1] < b[0] or b[1] < a[0] for p, t in enumerate(ts) for t2 in ts[p + 1:] for a in ivs[t] for b in ivs[t2])
    print(f"k={k} Q={Q} (2進 {bin(Q)[2:]}): 標的 {ts} の {len(ts)} 個が互いに素、各 r=2")
