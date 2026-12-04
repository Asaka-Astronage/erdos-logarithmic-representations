# Refutation degree for finite additive coverage

### 3.1 定理 E17-A：Koszul 完全性から動的 PC / PCR への一般持ち上げと標数 0 指数 $1/(K+1)$

$R_B := \mathbb{F}[x_1,\dots,x_N]/\langle x_i^2 - x_i\rangle$（$x_0=1$ 代入済み）、$f_n := \mathrm{ml}(F_n|_{x_0=1})/(2^K K!) \in R_B$（$M \le n \le N$、$\mathrm{char}(\mathbb{F})=0$ または $p > N+K+1$）とし、付随次数環を $E := \mathbb{F}[x_1,\dots,x_N]/\langle x_i^2\rangle$ とする。

**補題 3.1（Koszul 完全性 $\implies$ PC / PCR 次数下界）.**
平方無単項式に値域 $\Gamma = \mathbb{N}_0$（全次数）または $\Gamma = \mathbb{N}_0^2$（辞書式二重次数 $(|m|, |m \cap A|)$）の加法的重み $w$ を与え、$R_B$ の積で $w(m_1 m_2) \le w(m_1) + w(m_2)$（等号は $m_1 \cap m_2 = \varnothing$ のとき）とする。全 $f_n$ が同一の最高重み $\gamma_0 = w(f_n)$（第 1 成分 $2K$）と最高成分 $U_n = \mathrm{lt}_w(f_n) \in E$ を持ち、さらに総次数 $t \le d$ の範囲で $U_n$ たちの syzygy が全て Koszul 交換関係 $(U_m v, -U_n v)$ で張られると仮定する。
このとき、多重線形 PC の次数 $\le d$ で $\{f_n\}_{n=M}^N$ から導出される任意の $G \in R_B$ は静的表示
$$
G = \sum_{n=M}^N q_n f_n \quad \text{in } R_B, \qquad \max_{q_n \neq 0}\bigl(w(q_n) + \gamma_0\bigr) = w(G) \quad (\text{または } G = 0,\ q_n = 0)
$$
を持つ。特に $1$（$w(1) = 0 < \gamma_0$）は次数 $\le d$ の **PC および PCR** で導出できない。

**証明.** **還元小補題**: $G = \sum q_n f_n$ の最大重み $\gamma := \max (w(q_n)+\gamma_0)$ の第 1 成分が $\le d$ で、かつ $G = 0$ または $w(G) < \gamma$ とする。すると $\gamma$ 成分の和が $E$ で消えるので、乗数の $(\gamma - \gamma_0)$ 成分 $(\bar{q}_n)$ は総次数 $\le d$ の syzygy をなす。仮定より $(\bar{q}_n)$ は Koszul 関係 $(U_m v_{mn}, -U_n v_{mn})$（$w(v_{mn}) = \gamma - 2\gamma_0$）の和である。$v_{mn}$ を $R_B$ に持ち上げ、可換環 $R_B$ の恒等式 $\sum_{m<n}((f_m v_{mn}) f_n - (f_n v_{mn}) f_m) = 0$ を差し引くと、$G$ を変えず、また $w(f_m v_{mn}) \le \gamma - \gamma_0$ なので $\gamma$ 成分のみが完全に消えて最大重みが辞書式に真に下がる。$\Gamma$ の整礎性より有限回で $\max(w(\tilde{q}_n)+\gamma_0) = w(G)$ に達する。
**PC 導出長への帰納**: 公理 $f_n$ は $q_n=1$ で自明。線形結合 $\alpha G_1 + \beta G_2$ は帰納仮定の表示を線形結合し、最大第 1 成分が $\le d$ なので還元小補題を適用。乗算 $G = \mathrm{ml}(x_i G_1)$（$\deg G_1 \le d - 1$）では、帰納仮定より $G_1 = \sum q_n f_n$ かつ $\deg q_n \le \deg G_1 - 2K \le d - 1 - 2K$。よって $R_B$ で $G = \sum \mathrm{ml}(x_i q_n) f_n$ となり、$\deg(\mathrm{ml}(x_i q_n)) \le \deg q_n + 1 \le d - 2K$ なので最大第 1 成分が $\le d$。再び還元小補題を適用する。未簡約 PC および PCR からの射影（$x_0 \mapsto 1,\ x'_i \mapsto 1-x_i,\ x_i^a \mapsto x_i$）は次数を上げない（`Buss-Nordstrom_ProofComplexityAndSAT_2021.txt`）。$\square$

**定理 E17-A（動的 PC/PCR の下界と標数 0 指数改善）.**
固定した各 $K \ge 2$ に対し、定数 $c_K > 0$ が存在し、十分大きい $M$ と全ての $N \ge M$ について：
1. **全許容素数（$p > N+K+1$）および有理数上**:
   $$
   D_{\mathrm{PC}}(K, M, N; \mathbb{F}_p) = D_{\mathrm{PCR}}(K, M, N; \mathbb{F}_p) \ge c_K M^{1/16}.
   $$
2. **標数 0（$\mathbb{Q}$）上**:
   $$
   D_{\mathrm{PC}}(K, M, N; \mathbb{Q}) = D_{\mathrm{PCR}}(K, M, N; \mathbb{Q}) \ge c_K M^{\max(1/(K+1),\, 1/16)}.
   $$

**証明.** **(1)** は [既報の二重次数の証明](../polynomial-certificates/PROOF.md)が証明した全許容素数での二重次数 Koszul 完全性（$d \le c_K M^{1/16}$）に補題 3.1 を適用すれば直ちに従う。
**(2)** 標数 0 で [全終端に対する既報の次数下界](earlier-degree-bound.md)のブロック作用素 $C_{nm} = D_n U_m - U_m D_n$ の非対角絶対行和 $\rho_1 + \rho_2$ を精密化する。行 $(n, S)$（$|S|=b \le B$）を固定し、和 $n$ のマッチング $P = \{\{a_1, n-a_1\}, \dots, \{a_K, n-a_K\}\}$ を一様無作為に選ぶ（$L_n = \lfloor(n-1)/2\rfloor$）。$U_m D_n$ 由来の $\rho_1$ は既存評価通り $\le \frac{2K^2}{L_n}\binom{b}{2}\binom{\lfloor b/2\rfloor}{K-1} = O_K(b^{K+1}/L_n)$。
$D_n U_m$ 由来の $\rho_2$（$m \neq n$, $Q \subset S \cup P$, $Q \cap P \neq \varnothing$）を $Q$ の組合せ型 $\tau$（$K$ 辺のうち $S$ 内 $q_0$ 辺、混合 $q_1$ 辺、$P$ 内 $q_2$ 辺；$q_0+q_1+q_2=K,\ q_1+q_2 \ge 1$；型の総数は $K$ のみの関数）ごとに数える。頂点集合 $[K]$ 上に $q_2$ 本の $P$ 内辺で作る多重グラフ $G_\tau$ を置き、各頂点 $i$ に混合辺で使う端点個数 $d_1(i) \in \{0,1,2\}$ を付ける（$\deg_{G_\tau}(i) + d_1(i) \le 2$）。
- **非循環補題**: $G_\tau$ に頂点数 $v \ge 2$ の閉路 $C$ があれば、$C$ の各頂点 $i$ は両端点 $a_i, n-a_i$ をすべて使うので、$v$ 本の辺和方程式を足すと $v m = \sum_{i \in C}(a_i + (n-a_i)) = v n$ となり $m \neq n$ に矛盾。よって $G_\tau$ の各活性連結成分 $C$（頂点数 $v_C \ge 1$）は必ず道（パス）であり、$e_2(C) = v_C - 1$ 本の内部辺と $e_1(C) = \sum_{i \in C} d_1(i) \in \{0,1,2\}$ 本の混合辺を持つ。
- さらに $e_1(C) = 2$ の成分では両端点全てが使われるので、全 $v_C + 1$ 辺の和から
  $$
  (v_C + 1)m = v_C n + w_{C,1} + w_{C,2} \qquad (w_{C,1}, w_{C,2} \in S)
  $$
  が成り立つ。$m$ を固定すると、各活性成分 $C$ は $(a_i)_{i \in C}$ に階数 $v_C - 1$（$e_1=0$）または $v_C$（$e_1 \in \{1,2\}$）の一次独立方程式を課す。$e_1 = 0,1,2$ の成分数を $c_0, c_1, c_2$、頂点総数を $V_0, V_1, V_2$ とすると、$m$ 固定時の総階数は $R = (V_0 - c_0) + V_1 + V_2 = K - q_0 - c_2 \ge \max(1, c_1 + c_2)$ である。$b \le L_n - K + 1$ として 3 場合に分ける：
  - **場合 A（$q_0 \ge 1$）**: $S$ 内の $q_0$ 辺の選び方で和 $m$ が確定し高々 $b^{q_0+1}$ 通り。$m$ 固定のもと各 $c_1, c_2$ 成分の旧端点は各 $b$ 通り（$e_1=2$ では $w_{C,2}$ が $w_{C,1}$ と $m$ から一意に決まる）。確率は $(L_n - K + 1)^{-R}$ 以下なので寄与は $\frac{b^{q_0+1+c_1+c_2}}{(L_n-K+1)^R} \le \frac{b^{q_0+2}}{L_n-K+1}\bigl(\frac{b}{L_n-K+1}\bigr)^{R-1} \le \frac{b^{K+1}}{L_n-K+1}$（$q_0 \le K - 1$）。
  - **場合 B（$q_0 = 0,\ c_2 \ge 1$）**: 最初の $c_2$ 成分の両端点 $(w_{C,1}, w_{C,2}) \in S^2$（$b^2$ 通り）で $m$ が一意に確定。残りの $c_1 + c_2 - 1$ 成分は各 $b$ 通り。寄与は $\frac{b^{c_1+c_2+1}}{(L_n-K+1)^R} \le \frac{b^2}{L_n-K+1} \le \frac{b^{K+1}}{L_n-K+1}$。
  - **場合 C（$q_0 = 0,\ c_2 = 0$）**: $K = (V_0 - c_0) + V_1 \le V_0 + V_1 - c_0 \le K - c_0$ より $c_0 = 0,\ V_1 = K$。旧端点は $b^{c_1} \le b^K$ 通り。$m$ を固定した $K \times K$ 系 $A a + u m = v$ で $A$ が可逆なので、$a = A^{-1} v - (A^{-1} u) m$ は $m \in \mathbb{Z}$ を動かしても 1 次元アフィン直線上に限られ、少なくとも $K-1$ 座標が一意に拘束される。確率は $(L_n - K + 1)^{-(K-1)}$ 以下なので寄与は $\frac{b^K}{(L_n-K+1)^{K-1}} \le \frac{b^{K+1}}{L_n-K+1}$（$K \ge 2$）。

以上より $\rho_1 + \rho_2 \le C_K \frac{b^{K+1}}{L_n - K + 1}$。よって $b \le c_K M^{1/(K+1)}$ で $C \succ 0$ となり、`et_ge2_r3` §3 と補題 3.1 から标数 0 の PC/PCR 下界 $\ge c_K M^{1/(K+1)}$ を得る。$\square$

*(検算結果：`verify_e17_pc_and_rank.py` / [有限検算](verify_e17_pc_and_rank-results.txt) で $K=2,3,4$ の全組合せ型 $24+271+3762$ 種の非循環性・行列階数一致・指数上界、および $K=3, b=4$ の実測 $\rho_2$ と $K=1, M=10, N=11, \mathbb{F}_{101}$ での $\dim(\mathrm{NS})=\dim(\mathrm{PC})=133$ を確認済み。)*

---

### 3.2 定理 E17-B：未決だった $K = 1$ の次数 4 完全排除（静的 NS および動的 PC/PCR）

**定理 E17-B（$K=1$ の次数 3・次数 4 の全終端排除）.**
体 $\mathbb{F}$ は有理数または素体 $\mathbb{F}_p$（$p > N + 2$）とする。$K=1$ の有限被覆系 $\{x_0-1,\ x_i^2-x_i,\ R_n-1\ (M \le n \le N)\}$ について：
1. 全ての $M \ge 9$ と全ての $N \ge M$ で $D_{\mathrm{PC}}(1, M, N; \mathbb{F}) = D_{\mathrm{PCR}}(1, M, N; \mathbb{F}) \ge 4$。
2. 全ての $M \ge 25$ と全ての $N \ge M$ で $D_{\mathrm{PC}}(1, M, N; \mathbb{F}) = D_{\mathrm{PCR}}(1, M, N; \mathbb{F}) \ge 5$。

**証明.** 補題 3.1（全次数濾過）より、$U_n = \sum_{1 \le a < n/2} x_a x_{n-a}$（$M \le n \le N$）の syzygy 写像 $\delta : \bigoplus_{n=M}^N E_b \to E_{b+2}$ の核が $b=0,1$（(1)）および $b=2$（(2)）で Koszul 関係のみからなることを示せばよい。各 $U_n$ は添字和（重み）$n$ に関して斉次なので、$\delta$ は重み $W$ ごとに直和分解される。乗数 $q_n = \sum_{|S|=b} c_n(S) x_S$ に対し $f_W(S) := c_{W - \sum S}(S)$ と置き（$S \not\subseteq [1,N]$、重複元あり、$\sum S > W - M$、$\sum S < W - N$ のときは $0$ と拡張）、以下 $W$ を固定し $f = f_W$ と書く。$\delta_W(q) = 0$ は次と同値である：
$$
\sum_{S \in \binom{T}{b}} f(S) = 0 \qquad \forall T \in \binom{[1,N]}{b+2},\ \sum_{t \in T} t = W. \tag{$\bigstar_b$}
$$
$b = 0$ は重み $n$ が標的ごとに異なり $U_n \neq 0$（$n \ge 3$）なので自明。以下 $L := \lfloor (M-1)/2 \rfloor$ とおく。

**Part (1): $b = 1$（$M \ge 9 \implies L \ge 4$）.**
- *第 1 段（$x \in [1, L]$）*: 任意の相異なる $x, y \in [1, L]$ を取る。両者が $W - N$ 未満か両者が $W - M$ 超なら $f(x) = f(y) = 0$。そうでなければ $z := W - x - y$ は $z \le N - 1$ かつ $z \ge M - L > L$ を満たし、$T = \{x, y, z\} \subset [1, N]$ が有効。さらに $z = W - (x+y) > W - M$ より $f(z) = 0$ なので $f(x) + f(y) = 0$。$L \ge 3$ より 3 点 $\{1,2,3\}$ で $f(x) = 0$（$\forall x \in [1, L]$、$2 \neq 0$）。
- *第 2 段（$x > L$）*: 任意の $u \in [L, N-1]$ で $W - N \le u < u+1 \le W - M$ とする。$L - 1 \ge 3$ より $r \in [2, L]$ を $z := W - u - r \notin \{u, u+1\}$ となるよう選べる。$z \le N - 2$ かつ $z = W - (u+1) - (r-1) \ge M - (L-1) > L$。$\{r, u, z\}$ と $\{r-1, u+1, z\}$ に ($\bigstar_1$) を使い $f(r)=f(r-1)=0$ を入れると $f(u) = -f(z) = f(u+1)$。よって $f$ は $I = [L, \min(N, W-M)] \cap [W-N, N]$ 上で定数 $\kappa$。$L \ge W - N$ なら $f(L) = 0 \implies \kappa = 0$。$W - N > L$ なら任意の $x \in I$ に対し $r \in [1, L]$ を $z = W - x - r \neq x$ となるよう取れば $f(x) + f(z) = 0$；$z \notin I$ なら $f(z)=0 \implies \kappa=0$、$z \in I$ なら $2\kappa = 0 \implies \kappa = 0$。よって $f \equiv 0$。

**Part (2): $b = 2$（$M \ge 25 \implies L \ge 12$, $2, 3 \neq 0$ in $\mathbb{F}$）.**
- *第 1 段（$x, y \in [1, L]$）*: 任意の 3 点集合 $U = \{u_1, u_2, u_3\} \subset [1, L]$ を取る。$\sum U \le W - N$ または全対の和が $> W - M$ なら $U$ 上の全対で $f = 0$。そうでなければ $x_* := W - \sum U$ は $x_* \le N - 1$ かつ $x_* \ge M - L > L$ を満たし、$T = U \cup \{x_*\}$ で $x_*$ を含む全 3 対は $U$ の 2 点の和 $< 2L < M$ を除くので和 $> W - M$ となり消える。よって $\sum_{S \in \binom{U}{2}} f(S) = 0$ が全 3 点集合 $U \subset [1, L]$ で成立。$L \ge 5$ より任意の 4 点 $\{a,b,c,d\}$ で $2f(a,b)=2f(c,d)$、よって $f$ は $\binom{[1,L]}{2}$ 上で定数、さらに $3\cdot\text{const}=0$ より $f(x,y) = 0$（$\forall x,y \in [1,L]$）。
- *第 2 段（$r \in [1, L]$ での Koszul 抽出）*: $h(r, s) := f(r, s - r)$（$r \in [1, L],\ s \in \mathbb{Z}$）とおく。相異なる $r, y \in [1, L]$ と $s \in \mathbb{Z}$ が $2s + y - r \neq W$ を満たせば（$a = s - r, z = W - r - y - a$ に対し $z \neq a$）、$z \notin [1,N]$ や $z \in \{r, y\}$ の場合は 4 項全てが境界・第 1 段で $0$、そうでなければ $T = \{r, y, a, z\}$ に ($\bigstar_2$) と $f(r,y)=0, f(a,z)=0$ を適用して、常に
  $$
  h(r, s) + h(y, W - s) + h(y, s + y - r) + h(r, W - s - y + r) = 0 \tag{$\heartsuit'$}
  $$
  が成り立つ。$k = 0, 1, \dots, \lfloor (W-4)/2 \rfloor$ に関する帰納法で、全ての $r \in [1, L]$ に対し $h(r, k) = \phi(k)$ かつ $h(r, W - k) = -\phi(k)$ となる定数 $\phi(k)$ の存在を示す（$k \le 2$ は $h(r, k) = 0 = h(r, W - k)$ で自明）。
  $k' < k$ で成立を仮定する。$s = k \le (W-4)/2$ では $2s - W < 0 < r - y$ なので全ての $1 \le y < r \le L$ が ($\heartsuit'$) を使え、後ろ 2 項は $k' = k - (r-y) < k$ の帰納仮定で相殺し $h(r, k) + h(y, W - k) = 0$。よって定数 $\phi(k)$ が定まり $r \in [2, L]$ で $h(r, k) = \phi(k)$、$y \in [1, L-1]$ で $h(y, W - k) = -\phi(k)$。
  欠けている $A := h(1, k) - \phi(k)$ を消す。$s = k + 1$ でも $2s - W \le -2 < 1$ なので全 $y < r$ が有効であり、$(r,y) \in \{(3,1),(3,2),(4,2),(4,3),(5,3),(5,4)\}$（いずれも $h(1,k), h(L,W-k)$ に触れない）から定数 $\phi(k+1)$ が定まり $h(r, k+1) = \phi(k+1)\ (r=3,4,5)$、$h(y, W-k-1) = -\phi(k+1)\ (y=1,2,3,4)$。さらに $s = k + 2$（$2s - W \le 0 < 1$）の $(4,1),(4,2),(4,3)$ から $\phi(k+2) := h(4, k+2)$ が $h(y, W-k-2) = -\phi(k+2)\ (y=1,2,3)$ を満たす。$B := h(2, k+1) - \phi(k+1)$、$C := h(3, k+2) - \phi(k+2)$ とおき、$(2,1)$ at $k+1$、$(3,1)$ at $k+2$、$(3,2)$ at $k+2$ に ($\heartsuit'$) を適用すると
  $$
  A + B = 0, \qquad A + C = 0, \qquad B + C = 0 \implies A = B = C = 0.
  $$
  左右対称（$r \leftrightarrow L+1-y$）に $h(L, W-k) = -\phi(k)$ も従う（$L \ge 6$ で足りる）。
  残る端 $k \in \{\lfloor W/2 \rfloor - 1, \lfloor W/2 \rfloor\}$ の処理：$W = 2m$ 偶数なら、$s = m-1$ の $y < r$ で $h(r, m-1) = \phi(m-1)\ (r \ge 2)$、$h(y, m+1) = -\phi(m-1)\ (y \le L-1)$。次に $s = m$ で $r - y \ge 2$ を使うと $h(r, m) + h(y, m) = 0$（全 $r - y \ge 2$）となり、$L \ge 5$ の三角形 $\{1,3,5\}$ と連結性から全 $r \in [1, L]$ で $h(r, m) = 0$。最後に $s = m$ の $(2,1)$ と $(L, L-1)$ から $h(1, m-1) = \phi(m-1)$ および $h(L, m+1) = -\phi(m-1)$。
  $W = 2m + 1$ 奇数なら、同様に $s = m-1$ で $h(r, m-1) = \phi(m-1)\ (r \ge 2)$、$h(y, m+2) = -\phi(m-1)\ (y \le L-1)$；$s = m$ で $r - y \ge 2$ および $(r,y)$ ($r-y=1, 2 \le y < r \le L-1$) から $h(r, m) = \phi(m)\ (r \ge 3)$、$h(y, m+1) = -\phi(m)\ (y \le L-2)$。次に $s = m+1$（$2s - W = 1$ なので $r - y \ge 2$ は全て有効）の $(4,1)$ と $(5,2)$（$L \ge 7$ で $5 \le L-2$）から $h(1, m) = h(2, m) = \phi(m)$、すると $s = m$ の $(2,1)$ から $h(1, m-1) = \phi(m-1)$。対称に $(L, L-3), (L-1, L-4)$ at $s = m+1$ から $h(L-1, m+1) = h(L, m+1) = -\phi(m)$ と $h(L, m+2) = -\phi(m-1)$。
  最後に $s > W - M$ なら $h(1, s) = 0$ より $\phi(s) = 0$、$\phi(W-s) = -\phi(s)$ より $\phi$ は $[M, N] \cap [W-N, W-M]$ に台を持つ真の Koszul 関数である。
- *第 3 段（$\tilde{f}(x,y) := f(x,y) - \phi(x+y) \equiv 0$ の証明）*: $\tilde{f}$ は ($\bigstar_2$) と台条件を満たし、さらに $\min(x,y) \le L$ で $\tilde{f}(x,y) = 0$。よって相異なる $a, b, c \in [L+1, N]$（$c - 1 \notin \{a, b\}$）が $W - L + 2 \le a + b + c \le W - 1$ を満たせば、$r_1 = W - a - b - c \in [1, L-2]$ と $r_2 = r_1 + 1 \in [2, L-1]$ に対する $T_1 = \{r_1, a, b, c\}$ と $T_2 = \{r_2, a, b, c-1\}$ の ($\bigstar_2$) の差から（$c-1 = L$ でも $r_2 < L$ なので有効）
  $$
  \Delta_2 \tilde{f}(a, c) + \Delta_2 \tilde{f}(b, c) = 0 \qquad \bigl(\Delta_2 \tilde{f}(x, c) := \tilde{f}(x, c) - \tilde{f}(x, c-1)\bigr). \tag{$\spadesuit_L$}
  $$
  $c \in [L+1, N]$ を固定し $J_c := [\max(L+1, W-N-c),\ \min(N, W-M-c)]$ とおく。相隣る $x, x+1 \in J_c \setminus \{c-1, c\}$ の共通の相手 $b$ は区間 $[W-x-c-L+2,\ W-x-c-2] \subseteq [L+4, N-2]$（長さ $L-3 \ge 9$）から $\{x, x+1, c-1, c\}$ を避けて選べ、また $c-2$ と $c+1$ の跳躍も共通区間 $[W-2c-L+4, W-2c-2]$（長さ $L-5 \ge 7$）から 4 点を避けて選べる。よって $\Delta_2 \tilde{f}(x, c) = \alpha_c$ は $J_c \setminus \{c-1, c\}$ 上で定数である。任意の $x \in J_c \setminus \{c-1, c\}$ に対し、有効な $b \in [W-x-c-L+2, W-x-c-1] \setminus \{x, c-1, c\}$ は少なくとも $L - 5 \ge 7$ 個あり、単一の境界値 $b = W - M - c + 1$ を避けて 1 個選べば、$b \in J_c$（$2\alpha_c = 0$）か $b > W-M-c+1$ または $b < W-N-c$（$\Delta_2 \tilde{f}(b,c) = 0 \implies \alpha_c = 0$）のいずれかが成立し、$\alpha_c = 0$ を得る。
  最後に任意の $L + 1 \le x < y \le N$（$W-N \le x+y \le W-M$）に対し、$y \in J_x \setminus \{x-1, x\}$（$y > x$ より）なので $\Delta_2 \tilde{f}(y, x) = 0$、すなわち $\tilde{f}(x, y) = \tilde{f}(x-1, y)$。$x$ に関する帰納法で $x = L$ または $x+y < W-N$ に落ち、$\tilde{f}(x, y) = 0$ が全対で従う。$\square$


**階数から確率への段階。** 非ピボット座標を先に固定すると、独立な $R$ 座標の許容タプルは高々一つである。非復元抽出でその確率は $(L_n-K+1)^{-R}$ 以下。標数0の従来最良指数への真の改善域は $3\le K\le14$。次数4の排除から $K=1$ の次数の発散は未証明。
