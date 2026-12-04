"""玩具の類（Chen の 2-bounded 基底）で、Q を 2 の冪に限らないとき ν_pow が伸びるか。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import bases as et_kit
import cuts
X = 1 << 14
A = et_kit.chen_basis(X); S = set(A)
def U(Q, t):
    m = 0
    for x in A:
        if x > Q + t: break
        if (Q + t - x) in S:
            lo, hi = max(0, x - t), min(x, Q); m |= ((1 << (hi - lo + 1)) - 1) << lo
    return m
best = {}
for Q in range(2, 8193):
    E = [2 ** e for e in range(20) if 2 ** e < Q]
    ms = [U(Q, t) for t in E]
    assert all(ms)
    nu, mt = cuts.nu_exact(ms)
    j = Q.bit_length()
    if nu > best.get(j, (0,))[0]: best[j] = (nu, Q, bin(Q)[2:], [E[i] for i in mt], [et_kit.r(A, Q + E[i]) for i in mt])
for j in sorted(best): print("bits", j, best[j])
# 2 の冪の Q では
power_rows = []
for j in range(2, 14):
    Q = 1 << j; E = [2 ** e for e in range(j)]
    power_rows.append("Q=2^%d: ν=%d" % (j, cuts.nu_exact([U(Q, t) for t in E])[0]))
print("; ".join(power_rows))
