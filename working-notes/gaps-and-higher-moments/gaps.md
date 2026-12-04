# Gaps of asymptotic bases and weakly convex sets

Write $b_k=a_{k+1}-a_k$, $R=\limsup r_A$, $K=2\lfloor R/2\rfloor$, $\kappa_0=1.0937128$, and $\mu_t=(1-x)f_A(x)^2$. A late odd bound can be rounded down in the moment estimate because only the diagonal has odd multiplicity. For eventually nondecreasing gaps, $Z$ counts indices with zero gap increment and $J$ the total excess above one in positive increments (up to the current index). For $a_k\sim\alpha k^2$ set $\mu=\pi/(4\alpha)$.
#### 収束仮定を外す鍵：割線主要化補題（補題 2.1）

Hesse (4.6) は対数平均 $C_T \ge \kappa_1 m_T^2 - O(1/T)$（$m_T = L_T(\sqrt{\mu_t})$）を与えるため、$\mu_t$ が収束しない一般列で $\liminf b_k/k$ の上界を導くには、非凹関数 $h_K(y) = (K+2)y^2 - y^4$ に対する Jensen の壁を越える必要がある。

**補題 2.1（区間 $[0, \sqrt{M}]$ 上の割線主要化）**
$K \ge 8$ を偶数とし、$m_-(K; \kappa_0) := \frac{K + 2 - \kappa_0 - \sqrt{(K+2-\kappa_0)^2 - 8K}}{2}$ と置く。全ての偶数 $K \ge 8$ で $m_-(K; \kappa_0) < 2.5 < \frac{K+2}{3}$ が成り立つ。したがって $0 < M' < m_-(K; \kappa_0)$ に対し、関数 $g(y) = (K+2)y - y^3$ は $[0, \sqrt{M'}]$ 上で狭義単調増加（$g'(y) = K+2 - 3y^2 > 0$）であり、線形（ゆえに凹）な割線関数 $\psi_{M'}(y) := g(\sqrt{M'}) y$ が $[0, \sqrt{M'}]$ 上で $h_K(y) = y g(y) \le \psi_{M'}(y)$ を満たす。さらに $\psi_{M'}(y) - \kappa_1 y^2$ の導関数は $g(\sqrt{M'}) - 2\kappa_1 y \ge \sqrt{M'}(K+2 - M' - 2\kappa_1) > 0$ ゆえ、最大値は右端 $y = \sqrt{M'}$ で取られ、
$$\max_{y \in [0, \sqrt{M'}]} (\psi_{M'}(y) - \kappa_1 y^2) = (K + 2 - \kappa_1) M' - (M')^2 < (K + 2 - \kappa_0) M' - (M')^2 < 2K.$$
ゆえに $\limsup_{t\downarrow 0} \mu_t \le M < m_-(K; \kappa_0)$ なら $C_T \ge \kappa_1 m_T^2 - O(1/T)$ と矛盾する。$\square$

#### 定理 2.2（Hesse 強化版 `et_convex` §1）

$A = \{a_0 < a_1 < \cdots\} \subseteq \mathbb{N}_0$、$b_i = a_{i+1} - a_i$、$R = \limsup r_A(n) < \infty$、$K = 2\lfloor R/2\rfloor$ とする。$A$ が漸近二基底ならば $K \ge 8$（Hesse 定理 1.1(1)）であり、階差単調性も $\mu_t$ の収束も仮定せず次が成り立つ：
1. **傾き下界の厳密改良**：$\liminf_{k\to\infty} \frac{b_k}{k} \le \frac{\pi}{2 m_-(K; \kappa_0)}$。特に凸列の平坦歩幅 $Z(k)$ と飛躍 $J(k)$ について
   $$\limsup_{k\to\infty} \frac{Z(k) - J(k)}{k} \ge 1 - \frac{\pi}{2 m_-(K; \kappa_0)}.$$
   有理検算値（`verify_e11_convex.py`）：
   - $K = 8$（$R \le 9$）：$m_-(8; \kappa_0) > 2.4959$（旧 $2.43845$）、$\limsup \frac{Z-J}{k} > \mathbf{0.37064}$（真値 $0.37067$、旧 $0.35582$）。許容 $\alpha$ 域は $[0.12252, 0.31467]$ へ縮小。
   - $K = 10$（$R \le 11$）：$m_-(10; \kappa_0) > 2.331$（真値 $2.33276$、旧 $2.29844$）、$\limsup \frac{Z-J}{k} > \mathbf{0.32612}$（真値 $0.32664$、旧 $0.31658$）。
2. **二次漸近列 $a_k \sim \alpha k^2$（$\mu = \pi/(4\alpha)$）の表現数下界改良**：$K \ge \mu + \frac{\kappa_0 \mu}{\mu - 2}$。具体的な傾き $b_k/k \to c$ での有理検算済み改良（`verify_e11_convex.py`）：
   - $c = 1/2$：$\limsup r_A \ge 6 \to \mathbf{8}$
   - $c = 7/10$：$\limsup r_A \ge 12 \to \mathbf{14}$
   - **$c = 3/4$（`et_convex` の代表例）**：$Q_{26}(2\pi_{\mathrm{hi}}/3) = 0.03409\ldots > 0$ を純有理数で検証し $K \le 26$ を完全排除 $\implies \limsup r_A \ge 26 \to \mathbf{28}$！
   - $c = 77/100$：$\ge 54 \to \mathbf{58}$、$c = 78/100$：$\ge 148 \to \mathbf{162}$。
3. **穴の下アーベル密度（基底性なし）**：$a_k \sim \alpha k^2$、$R < \infty$ なら $p_0 \ge \max\!\left(0, \frac{\mu^2 - (K+2-\kappa_0)\mu + 2K}{2K}\right)$。特に臨界係数 $\alpha = \pi/8$（$\mu = 2$）では $p_0 \ge \frac{\kappa_0}{K} = \frac{1.0937128}{K}$（旧 $\frac{1}{K}$、例：$K=8$ で $0.125 \to 0.136714$）。

### 2.3 弱化だが意味のある新結果（C2）：Bloom 2025 $L^3$-control の弱凸列への伝播

**参照論文**：`literature/canon/26_additive_combinatorics/lib/Bloom_Control_2025.txt`（T. F. Bloom, *Control and its applications in additive combinatorics*, `arXiv:2501.09470`, 2025）Definition 1（$L^3$-control $\kappa(A)$）、Lemma 4（狭義凸集合の $L^3$-control：$\kappa(A) \lesssim |A|^{-1}$）、Theorems 1–2（$E(A) \ll_\varepsilon |A|^{123/50+\varepsilon}$, $|A+A| \gg_\varepsilon |A|^{30/19-\varepsilon}$, $|A-A| \gg_\varepsilon |A|^{6681/4175-\varepsilon}$）。

**補題 2.3（弱凸→狭義凸の $L$ 分解）**
$B = \{a_0 < a_1 < \cdots < a_{m-1}\} \subset \mathbb{R}$ が弱凸（階差 $b_i = a_{i+1} - a_i$ が非減少）であり、等階差の最大連長が $\le L$ であるとする（特に整数列で $r_B(n) \le K$ なら、等階差の連長 $s$ は内部に重複和 $\ge \lfloor(s+1)/2\rfloor$、厳密には中央和に $r \ge s$ を作るため $L \le K-1$ が成り立つ）。このとき添字の法 $L$ による分割 $B = \bigsqcup_{r=0}^{L-1} B_r$（$B_r = \{a_{r + jL}\}$）において、**各 $B_r$ は狭義凸**である。

**証明（3 行）**：$B_r$ の連続階差は $\tilde{b}_j = a_{r+(j+1)L} - a_{r+jL} = \sum_{u=0}^{L-1} b_{r+jL+u}$。$b_i$ は非減少なので各項で $b_{r+(j+1)L+u} \ge b_{r+jL+u}$。仮に $\tilde{b}_{j+1} = \tilde{b}_j$ なら全ての $u \in [0, L-1]$ で等号が成立し、特に $b_{r+jL} = b_{r+jL+1} = \cdots = b_{r+(j+2)L-1}$ となって長さ $2L > L$ の等階差連が生じ矛盾。$\square$

**系 2.4（連長 $\le L$ の弱凸集合の $L^3$-control と和集合評価）**
任意の有限集合 $X$ に対し $r_{B - X}(n) = \sum_{r=0}^{L-1} r_{B_r - X}(n)$ なので Minkowski 不等式（$L^3$ ノルム）と Bloom 2025 Lemma 4（$\|r_{B_r - X}\|_3 \ll (\log |B_r|)^{1/3} |B_r|^{1/3} |X|^{2/3}$、あるいは Definition 1 の $\kappa(B_r) \ll (\log m)/|B_r|$）および Hölder 不等式より、
$$\|r_{B - X}\|_3 \le \sum_{r=0}^{L-1} \|r_{B_r - X}\|_3 \ll (\log m)^{1/3} L^{2/3} |B|^{1/3} |X|^{2/3}, \qquad \kappa(B) \ll \frac{L^2 \log m}{|B|}.$$
これを Bloom 2025 Theorem 10（control から加法的エネルギー・和集合・差集合への一般帰結）に代入すると、最大連長 $\le L$ の弱凸集合 $B$ に対し（特に $r_B \le K$ なら $L \le K-1$）：
$$E(B) \ll_\varepsilon L^{27/25} |B|^{123/50+\varepsilon}, \qquad |B+B| \gg_\varepsilon L^{-22/19} |B|^{30/19-\varepsilon}, \qquad |B-B| \gg_\varepsilon L^{-5012/4175} |B|^{6681/4175-\varepsilon}.$$
（注：Bloom 2025 の補題4・定理1に、等階差連を許す弱凸集合を狭義凸部分列へ分割する議論を適用した。）

---

**Hole density.** For a sequence with the indicated quadratic asymptotic and bounded representation count, let $d_t$ be the Abel mass of missing sums. The proof yields $\liminf_T L_T d_t\ge\max(0,Q_K(\mu)/(2K))$, where $Q_K(u)=u^2-(K+2-\kappa_0)u+2K$. At $\alpha=\pi/8$ this is $\kappa_0/K$. This conclusion concerns logarithmic block averages; the claimed improvement for the unaveraged lower Abel density is withdrawn. [Earlier gap inequalities](../../CONVEX-GAPS.md) · [Bloom, Lemma 4 and Theorem 1](https://arxiv.org/abs/2501.09470)
