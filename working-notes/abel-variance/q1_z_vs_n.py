"""問1：Z の一意表現の基底の構成（Nathanson 2003 の A_k = A_{k-1} ∪ {a_k+u, -a_k}）を段ごとに再現し、
同じ段を N で行うと何が起きるかを整数で示す。全て整数の計算。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
import sys, itertools
import bases as K

def unordered_sums(A):
    d = {}
    for i, a in enumerate(A):
        for b in A[i:]:
            d.setdefault(a + b, []).append((a, b))
    return d

print("== (a) Z での貪欲（公開例の z_unique_basis と同じ規則を段ごとに） ==")
A = [0]; L = 12
stage = 0
for n in sorted(range(-L, L + 1), key=abs):
    S = unordered_sums(A)
    if n in S: continue
    big = 10 * (max(abs(x) for x in A) + abs(n) + 1)
    new = [big + n, -big]
    old_span = max(abs(s) for s in S)
    newsums = [new[0] + new[1], 2 * new[0], 2 * new[1]] + [x + a for x in new for a in A]
    others = [s for s in newsums if s != n]
    stage += 1
    # 打ち消しの検査：標的 n は「大+（-大）」でしか作れていない。他の新しい和は全て古い和の範囲の外
    assert all(abs(s) > old_span for s in others) and len(set(newsums)) == len(newsums)
    if stage <= 5 or stage == 12:
        print(f" 段{stage}: 標的 u={n:>3}, 足す対=({new[0]},{new[1]}), |対の元|/|u|≥{abs(new[1])//max(1,abs(n))}, 古い和の範囲=[-{old_span},{old_span}], 他の新しい和の絶対値の最小={min(abs(s) for s in others)}")
    A += new
S = unordered_sums(A)
assert all(len(v) == 1 for v in S.values()) and all(n in S for n in range(-L, L + 1))
print(f" 結果: |A|={len(A)}, [-{L},{L}] を非順序で一意に覆い、全ての和が一意（検算済）")
# 局所性の欠損：標的 n の表示が |n| より大きい元を使う割合
nonlocal_ = sum(1 for n in range(-L, L + 1) if max(abs(x) for x in S[n][0]) > abs(n))
print(f" 局所性の欠損: [-{L},{L}] の {2*L+1} 個の標的のうち {nonlocal_} 個が |n| より大きい元を使う")
for x in (12, 100, 1000, 10**4, 10**6):
    c = sum(1 for a in A if abs(a) <= x); print(f"   A(-{x},{x})={c}, 対の数 {c*(c+1)//2} 対 標的の数 {2*min(x,L)+1}（|n|≤min(x,{L}) を覆うのに必要）")

print("== (b) 同じ段を N で：対 {a+u, -a} が両方 ≥0 ⇒ 0 ≤ 両方 ≤ u（打ち消しなし）==")
# N で非順序の一意表現（＝順序つき r ≤ 2）で [0,N] を覆う集合を全数探索
def best_unique_prefix(maxN):
    out = {}
    for N in range(1, maxN + 1):
        wit = []
        for mask in range(1 << N):           # 0 は必ず入れる
            A = [0] + [i + 1 for i in range(N) if (mask >> i) & 1]
            S = unordered_sums(A)
            if all(n in S for n in range(N + 1)) and all(len(v) == 1 for v in S.values()):
                wit.append(A)
        out[N] = wit
    return out
res = best_unique_prefix(8)
for N, w in res.items(): print(f" N={N}: [0,N] を覆い全ての和が一意の A⊂[0,N] の個数 = {len(w)}", w[:3])
# 貪欲の一手ごと：A={0,1,3} で標的 5 に対する全ての候補
A = [0, 1, 3]
print(" A={0,1,3}（[0,4] を一意に覆う唯一の型）で標的 5 を足すときの全候補：")
for c in range(0, 6):
    if c in A: continue
    if (5 - c) in A or 5 - c == c or True:
        B = sorted(A + [c]); S = unordered_sums(B)
        if 5 in S:
            col = {s: v for s, v in S.items() if len(v) > 1}
            print(f"   c={c}: 5 の表示 {S[5]}, 衝突 {col}")
# 二つ同時に足す場合も（Nathanson の対）：x+y=5, 0≤x≤y≤5
for x in range(0, 3):
    y = 5 - x
    B = sorted(set(A + [x, y])); S = unordered_sums(B)
    col = {s: v for s, v in S.items() if len(v) > 1}
    print(f"   対 ({x},{y}): 衝突 {col}")

print("== (c) 数え上げ：N では [0,n] の標的は A∩[0,n] だけで作る ⇒ A(n)(A(n)+1)/2 ≥ n+1 ==")
for name, A, N, Kk in K.hard_instances():
    s = sorted(A)
    ok = all((lambda c: c * (c + 1) // 2 >= n + 1)(sum(1 for a in s if a <= n)) for n in range(N + 1))
    print(f" {name}: 全ての n≤N で A(n)(A(n)+1)/2 ≥ n+1 : {ok}")
Z = K.z_unique_basis(30)
for x in (5, 10, 20, 30):
    c = sum(1 for a in Z if abs(a) <= x); print(f" Z の一意基底: x={x}, A(-x,x)={c}, 対の数 {c*(c+1)//2} < 標的の数 {2*x+1} : {c*(c+1)//2 < 2*x+1}")
