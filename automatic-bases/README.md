# Automatic additive bases and unbounded representations

Albayrak's Theorem 74 proves the integer-base case, with a polynomial lower bound along a subsequence. The argument below records an extension of the equal-length-block construction to a regular language of unique positional representations with exponentially growing place values. The mixed-cover corollary concerns at least one of the two **self**-representation functions. The proof also applies to fixed higher order. These are grade B expository results. An internal ChatGPT review accepted the argument, checked 5,898 small DFAs and tested Fibonacci and Pell systems. No Lean proof or independent proof audit is recorded. [Albayrak, *Sparse Automatic Sets*, Chapter 5](https://uwspace.uwaterloo.ca/items/11948f69-5970-4551-b092-0a52928d3c84) · [Bell, Hare and Shallit](https://arxiv.org/abs/1710.08353)

## 記号
- 数系: 整数列 U = (U_0 < U_1 < …) で U_0 = 1、桁の集合 Σ = {0,…,s−1}。語 w = d_{ℓ−1}…d_0 の値は val(w) = Σ_i d_i U_i（線形）。
  妥当な表現の言語 V ⊆ Σ* が正規で、各 n ∈ ℕ が先頭 0 なしの V の語で一意に表され、かつ U_ℓ ≤ C·θ^ℓ（ある θ > 1）かつ U_ℓ ≥ c·θ'^ℓ（θ' > 1）。
  例: 底 k（U_i = k^i、V = Σ*）、Zeckendorf（Fibonacci）、Pell、Pisot 型の線形数系。
- A ⊆ ℕ が U-自動 ⇔ L_A = {A の元の正規表現（先頭 0 なし）} が正規。
- r_A(n) = #{(a,b) ∈ A×A : a+b = n}（順序付き）。

## 定理
U-自動集合 A について、次のどちらかが成り立つ。
 (i) A(N) := #(A ∩ [0,N]) = O((log N)^d)（ある d）。特に A は2次の漸近基底ではない。
 (ii) すべての m に対し r_A(N_m) ≥ 2^m となる N_m がある。特に sup r_A = ∞。
系1: U-自動な2次の漸近基底 A は lim sup r_A(n) = ∞（Erdős–Turán #28 は U-自動集合の族で成立）。
系2: U-自動な B, C で B + C が余有限なら、r_B と r_C の少なくとも一方は非有界。

## 証明
1. 二分法（Szilard–Yu–Zhang–Shallit 1992 "Characterizing regular languages with polynomial densities"、Ginsburg–Spanier の bounded language）: 正規言語 L は、長さ ≤ ℓ の語数が O(ℓ^d) となる（多項式）か、そうでなければ語 u, z と可換でない x, y（xy ≠ yx）で u{x,y}*z ⊆ L となるものがある。
   （最小 DFA の有用な状態が2つの異なる単純閉路に乗るとき非多項式、という特徴付けから。異なる閉路のラベル x, y について xy ≠ yx でなければ同じ原始語の冪で、2つの閉路は同じ状態列を辿る — 決定性のため — ので一致する。）
2. (i) の場合: A ∩ [0, U_ℓ) は長さ ≤ ℓ の語に対応するので A(U_ℓ) = O(ℓ^d)、U_ℓ ≥ cθ'^ℓ より A(N) = O((log N)^d)。漸近基底なら [n_0, N] ⊆ (A∩[0,N]) + (A∩[0,N]) で A(N)^2 ≥ N − n_0 + 1、矛盾。
3. 非多項式の場合: v = xy、w = yx とおく。|v| = |w| =: L、v ≠ w。ε ∈ {0,1}^m に対し W_ε = u s_1 … s_m z（s_i = v if ε_i = 0、w if ε_i = 1）は u{x,y}*z ⊆ L_A の元。
   val は線形なので、桁位置 p_i = (m−i)L + |z| として val(W_ε) = val(u·0^{mL+|z|}) + Σ_i val(s_i · 0^{p_i}) + val(z)。
   ε と補ベクトル 1−ε について val(W_ε) + val(W_{1−ε}) = 2val(u0^{…}) + Σ_i [val(v0^{p_i}) + val(w0^{p_i})] + 2val(z) =: N_m（ε によらない）。
   W_ε は同じ長さの相異なる妥当な語（L_A ⊆ V、正規表現）なので一意性から値は相異なる。よって (val W_ε, val W_{1−ε}) は相異なる 2^m 個の順序対で、和は N_m。r_A(N_m) ≥ 2^m。∎
4. 系2: B(N)C(N) ≥ N − n_0 + 1 より B, C の両方が (i) にはならない。(ii) の側の表現関数が非有界。∎

## 系3（h 次）
h ≥ 2、U-自動な h 次の漸近基底 A（十分大きい n はすべて A の h 個の和）について r_{A,h}（順序付き h 組の数）は非有界。
証明: (i) の側なら A(N)^h ≥ N − n_0 + 1 に反する。(ii) の側なら a_0 ∈ A を固定し、(val W_ε, val W_{1−ε}, a_0, …, a_0) は和 N_m + (h−2)a_0 の相異なる 2^m 個の順序 h 組。∎
