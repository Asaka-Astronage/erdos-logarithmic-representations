"""補題G の検算：a+2b の世界（M＝偶数番の桁だけに 1 がある数）で、Q_k = 2^(2k+1) + (4^k-1)/3、標的 t=4^i (0≤i<k) の
U_t は一つの区間 [max(0, a-2t), a-t]（a=(4^k-1)/3）で、互いに素。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
def ev(n): return sum(((n >> i) & 1) << i for i in range(0, n.bit_length() + 1, 2))
def inM(n): return ev(n) == n
for k in range(1, 30):
    Q = 2 ** (2 * k + 1) + (4 ** k - 1) // 3; a = (4 ** k - 1) // 3
    ivs = []
    for i in range(k):
        t = 4 ** i; n = Q + t
        x = ev(n); b2 = n - x
        assert b2 % 2 == 0 and inM(x) and inM(b2 // 2)       # 表示 n = x + 2b（一意：x は偶数番の桁、2b は奇数番の桁）
        assert x == a - t
        lo, hi = max(0, x - t), min(x, Q); assert lo <= hi; ivs.append((lo, hi))
    assert all(ivs[i][1] < ivs[j][0] or ivs[j][1] < ivs[i][0] for i in range(k) for j in range(i))
print("k=1..29 で k 個の標的が互いに素（ν ≥ k、表示数 1）")
