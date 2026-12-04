"""問2：a+2b（Moser）と A+B（別の集合）では、なぜ N の中で一意にできるか。効くのは「二つの因子が同じ関数であること」。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
import math
from pos import *
print("== (a) Moser：F(z)F(z^2) = 1 + z + ... + z^{4^k-1}（整数の恒等式）==")
for k in range(1, 8):  # L1 は k≤7（4^7=16384 < 2^15）
    Mo = [n for n in K.moser_a2b(4 ** k - 1) if n <= (4 ** k - 1)]
    Mo = [n for n in Mo if n < 4 ** k]
    d = rep(Mo, Mo, 2)
    full = all(d.get(n, 0) == 1 for n in range(4 ** k)) and max(d) == 3 * max(Mo)
    # a,b は 4^k 未満の Moser 数、a+2b ≤ 3(4^k-1)/3 = 4^k - 1
    N = 4 ** k
    l1 = L1_abel({n: 1 for n in range(N)}, 1.0, M=max(1 << 15, 8 * N))
    print(f" k={k}: |M|={len(Mo)}, a+2b が [0,{N-1}] を各1回・溢れなし: {full},  ∫|F(θ)F(2θ)|={l1:.3f},  ∫|F|^2=|M|={len(Mo)},  √(Σr)={math.sqrt(N):.0f}")
print("== (b) 別の集合 A+B（Ev + Od、係数は 1 と 1）でも N の中で一意 ==")
for k in range(1, 7):
    N = 4 ** k
    Ev = [n for n in range(N) if all(((n >> i) & 1) == 0 for i in range(1, 40, 2))]
    Od = [n for n in range(N) if all(((n >> i) & 1) == 0 for i in range(0, 40, 2))]
    d = rep(Ev, Od, 1)
    print(f" k={k}: Ev+Od が [0,{N-1}] を各1回・溢れなし: {all(d.get(n,0)==1 for n in range(N)) and max(d)==N-1}")
print("== (c) 対角の偶奇は Z の一意表現の基底でも同じ（r(2a) が奇数）⇒ 偶奇は N と Z を分けない ==")
Z = K.z_unique_basis(30); d = rep(Z)
sZ = set(Z)
print(" Z の一意基底：全ての n で r(n) ≡ 1_A(n/2) (mod 2):", all((v % 2 == 1) == (n % 2 == 0 and n // 2 in sZ) for n, v in d.items()), " 順序つき r の値の集合:", sorted(set(d.values())))
for name, A, N, Kk in K.hard_instances():
    d = rep(A); s = set(A)
    assert all((v % 2 == 1) == (n % 2 == 0 and n // 2 in s) for n, v in d.items())
print(" N の難例でも同じ（検算済）。非順序で数えれば一意表現は偶奇と両立する（Z の例）。")
print("== (d) 同じ集合なら |F(z)·F(z)| = |F(z)|^2 が点ごとに成り立つ：∫|R| = |A|（Parseval）。難例で検算 ==")
for name, A, N, Kk in K.hard_instances():
    d = rep(A); l1 = L1_abel(d, 1.0)
    print(f" {name}: ∫|Σ r_A(n)e(nθ)| = {l1:.6f}, |A| = {len(A)}")
