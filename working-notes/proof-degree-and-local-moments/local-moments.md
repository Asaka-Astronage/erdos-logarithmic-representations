# Finite representation constraints at fixed total degree

**次数規約と小次数表の証明。** SA では各二次制約 $g_n$ に掛けるリテラル積 $\chi$ に対し $\deg(g_n\chi)\le d$ とする。SOS は $2t\le d$。各標的での被覆は $M\le n\le N$ に限る。固定平均 $\lambda$ の正の係数から近傍へ移す際、$t>d+1$ の係数を固定し、最初の $d+1$ 係数を階乗モーメントの可逆な系で解き直す。平均に連続なので小さい閉近傍で全てが一様に正となる。近傍内で最大ブロック重みと平均のずれをそれぞれ十分小さく選べる。下限制約のない標的はダミーで近傍の上端まで埋める。表の値は十分値で、より小さい値の不可能性は示していない。

### 2.1 問題設定と階層の対応
整数 $K \ge 1,\ M \ge 1,\ N \ge M$ に対し、変数 $x_0 = 1$ と $x_1, \dots, x_N \in \{0, 1\}$、順序付き表現数
$$
R_n(x) = \sum_{i=0}^n x_i x_{n-i} = 2x_n + \mathbf{1}_{2\mid n} x_{n/2} + 2\sum_{r=1}^{m_n} x_r x_{n-r} \qquad \bigl(m_n := \lfloor (n-1)/2 \rfloor\bigr)
$$
を考える（$n > N$ のときは $x_j = 0\ (j > N)$ と読む）。有限被覆制約は
$$
g_n^-(x) := R_n(x) - 1 \ge 0 \quad (M \le n \le N), \qquad g_n^+(x) := K - R_n(x) \ge 0 \quad (1 \le n \le 2N)
$$
である（$N < n \le 2N$ の終端超過上限を含めても、省いてもよい）。

1. **全距離 $d$ 点 GE5（局所凸包 LP 第 $d$ 階）**: 共通の $d$ 点周辺表 $y = (y_S)_{S \subseteq [N],\, |S| \le d}$（$y_\varnothing = 1$）が存在し、各標的 $n$ ごとに $\{0,1\}^N$（あるいは $\{0,1\}^n$）上の確率分布 $\mu_n$ であって、$\mathrm{supp}(\mu_n) \subseteq \{x : \mathbf{1}_{M\le n\le N} \le R_n(x) \le K\}$ かつ全ての $|S| \le d$ で $\mathbb{E}_{\mu_n}[x_S] = y_S$（ただし $x_S := \prod_{v \in S} x_v$）を満たすものが存在すること。これは $1 \le R_n \le K$ に対する Sherali–Adams 第 $d$ 段緩和を含む（総次数規約）。
2. **Lasserre / Putinar SOS 第 $t$ 段（次数 $2t$）**（`Laurent_SOSMomentMatrices_2009.txt` 式 (4.3)–(4.8)）: 切断モーメント列 $y = (y_S)_{|S| \le 2t}$ に対応する実線形汎関数 $L_y$（$x_0 - 1, x_i^2 - x_i$ で商を取った多重線形基底上）が $y_\varnothing = 1$、モーメント行列 $M_t(y) \succeq 0$、および全ての局所化行列
   $$
   M_{t-1}\!\bigl((R_n - 1)y\bigr) \succeq 0 \quad (M \le n \le N), \qquad M_{t-1}\!\bigl((K - R_n)y\bigr) \succeq 0 \quad (1 \le n \le 2N)
   $$
   を満たすこと。双対的には $-1 \notin \mathbf{M}_{2t}(\{R_n - 1\}_{n=M}^N \cup \{K - R_n\}_{n=1}^{2N}) \pmod{\langle x_0 - 1, x_i^2 - x_i \rangle}$ である。

### 2.2 三つの基本補題（完全証明）

**補題 2.1（二段構成による $d$ 点頂点周辺の一致と Lasserre 移行）.**
$N \ge 1$、$(q_1, \dots, q_N) \in [0, 1]^N$ とし、大域積測度 $\mu_{\mathrm{glob}} = \bigotimes_{i=1}^N \mathrm{Bernoulli}(q_i)$ のモーメント $y_S = \prod_{i \in S} q_i$（$|S| \le d$）を考える。ある標的 $n$ に対し、$[N]$ の互いに素な部分集合族（ブロック）$P_1, \dots, P_m$（各 $|P_r| \in \{1, 2\}$）と、残余集合 $R_{\mathrm{rem}} = [N] \setminus \bigcup_{r=1}^m P_r$ を固定する。各ブロック指示子 $E_r := \prod_{v \in P_r} x_v$ の積測度での期待値を $w_r := \prod_{v \in P_r} q_v \in [0, 1]$ とする。
もし $\{0,1\}^m$ 上の確率分布 $\nu$ が $\bigotimes_{r=1}^m \mathrm{Bernoulli}(w_r)$ と次数 $d$ までの全モーメントで一致する（すなわち全ての $I \subseteq [m],\ |I| \le d$ で $\mathbb{E}_\nu[\prod_{r \in I} E_r] = \prod_{r \in I} w_r$）ならば、次の二段分布 $\mu_n$ は $\{0,1\}^N$ 上の確率分布であり、全ての $|S| \le d$ で $\mathbb{E}_{\mu_n}[x_S] = y_S$ を満たす：
- 第 1 段：$E = (E_1, \dots, E_m) \sim \nu$ を引く。
- 第 2 段：$E$ を条件付けて、ブロックごとに独立に $(x_v)_{v \in P_r}$ を積測度 $\bigotimes_{v \in P_r} \mathrm{Bernoulli}(q_v)$ の条件付き分布（$E_r = 1$ なら全 $1$；$|P_r|=2$ で $E_r = 0$ なら $(1,0),(0,1),(0,0)$ を確率 $\frac{q_u(1-q_v)}{1-w_r}, \frac{(1-q_u)q_v}{1-w_r}, \frac{(1-q_u)(1-q_v)}{1-w_r}$ で引く。$w_r=1$ なら $E_r=1$ 確実）から引き、$v \in R_{\mathrm{rem}}$ は独立に $\mathrm{Bernoulli}(q_v)$ から引く。

さらに各標的 $n$ でこの $\mu_n$ が $\mathrm{supp}(\mu_n) \subseteq \{x : \mathbf{1}_{M\le n\le N} \le R_n(x) \le K\}$ を満たすなら、$t = \lfloor d/2 \rfloor$ に対して $y$ は **Lasserre 第 $t$ 段の全ての条件**（$M_t(y) \succeq 0$ および全ての $M_{t-1}((R_n - 1)y) \succeq 0$, $M_{t-1}((K - R_n)y) \succeq 0$、さらには標的 $n$ のみに依存し許容域上で非負な任意の次数 $\le 2t$ 多項式 $g_n$ の局所化行列 $M_{t - \lceil \deg g_n/2\rceil}(g_n y) \succeq 0$）を満たす。

**証明.** 任意の $S \subseteq [N]$（$|S| \le d$）を $S_{\mathrm{rem}} = S \cap R_{\mathrm{rem}}$ と $T = \{r \in [m] : S \cap P_r \neq \varnothing\}$ に分ける。ブロックが互いに素なので $|T| \le |S| \le d$。各 $r \in T$ について、$f_r(E_r) := \mathbb{E}[\prod_{v \in S \cap P_r} x_v \mid E_r]$ は $E_r \in \{0,1\}$ の一次式であり、条件付き分布の定義から $\mathbb{E}_{\mathrm{Bern}(w_r)}[f_r(E_r)] = \prod_{v \in S \cap P_r} q_v$ である。第 2 段の条件付き独立性より
$$
\mathbb{E}_{\mu_n}[x_S] = \left(\prod_{v \in S_{\mathrm{rem}}} q_v\right) \mathbb{E}_\nu\!\left[\prod_{r \in T} f_r(E_r)\right].
$$
$\prod_{r \in T} f_r(E_r)$ は $(E_r)_{r \in T}$ の次数 $\le |T| \le d$ の多重線形多項式なので、$\nu$ の $d$ 次モーメント一致により $\mathbb{E}_\nu[\prod_{r \in T} f_r(E_r)] = \prod_{r \in T} \mathbb{E}_{\mathrm{Bern}(w_r)}[f_r(E_r)] = \prod_{r \in T}\prod_{v \in S \cap P_r} q_v$。よって $\mathbb{E}_{\mu_n}[x_S] = y_S$。
Lasserre 条件については、次数 $\le t$ の任意の多項式 $f$ に対し $f^T M_t(y) f = \mathbb{E}_{\mu_{\mathrm{glob}}}[f(x)^2] \ge 0$（全 $q_i \in (0,1)$ なら厳密正定値）。また次数 $\le t - \lceil \deg g_n/2\rceil$ の任意の多項式 $f$（$j > n$ の未来変数を含んでよい）に対し $\deg(f^2 g_n) \le 2t \le d$ なので、$f^T M_{t-\lceil\deg g_n/2\rceil}(g_n y) f = L_y(f^2 g_n) = \mathbb{E}_{\mu_n}[f(x)^2 g_n(x)] \ge 0$。$\square$

---

**補題 2.2（一様 Poisson 切断モーメント一致補題：初等・非漸近）.**
任意の整数 $d \ge 2$ と $\Lambda_{\max} \ge \lambda_{\min} := 32 d$ に対し、$h := \lceil 6 e \Lambda_{\max} \rceil$ とおく。すると任意の $\mu \in [\lambda_{\min}, \Lambda_{\max}]$ に対し、正実数 $\alpha_1(\mu), \dots, \alpha_h(\mu)$ および閉形式の実数
$$
\eta_t(\mu) := \begin{cases} (-1)^{t-1} \dfrac{(d+1)_t}{\mu^t} & (1 \le t \le d+1), \\ 0 & (d+1 < t \le h) \end{cases}
$$
（ただし $(a)_t = a(a-1)\cdots(a-t+1)$）が存在し、次を満たす：
1. 全ての $j \in \{0, 1, \dots, d\}$ について
   $$
   \sum_{t=\max(1,j)}^h \alpha_t(\mu) \frac{\mu^{t-j}}{(t-j)!} = 1, \qquad \sum_{t=\max(1,j)}^h \eta_t(\mu) \frac{\mu^{t-j}}{(t-j)!} = \delta_{j, 0}.
   $$
2. 全ての $t \in \{1, \dots, h\}$ と全ての $\mu \in [\lambda_{\min}, \Lambda_{\max}]$ について
   $$
   \frac{1}{2} e^{-\mu} \le \alpha_t(\mu) \le \frac{3}{2} e^{-\mu}, \qquad |\eta_t(\mu)| \le 1.
   $$

**証明.** まず $\eta$ について：$u_t := \eta_t(\mu) \frac{\mu^t}{t!} = (-1)^{t-1} \binom{d+1}{t}$ ($1 \le t \le d+1$) とおくと、任意の次数 $\le d$ 多項式 $Q$ に対し $(d+1)$ 階差分が $0$ なので $\sum_{t=1}^{d+1} u_t Q(t) = Q(0) - \sum_{t=0}^{d+1}(-1)^t \binom{d+1}{t} Q(t) = Q(0)$。$Q(t) = (t)_j$ に適用して $\mu^{-j}$ を掛けると第 2 式を得る。また $\mu \ge 32 d > d+1$ より $|\eta_t(\mu)| \le 1$。
次に $\alpha$ について：$p_t(\mu) := e^{-\mu} \mu^t / t!$（$\mathrm{Poisson}(\mu)$ 質量）とし、節点 $x_r = d + r$（$r = 0, \dots, d$）の Lagrange 基底多項式 $L_r(x) = \prod_{s \neq r} \frac{x - x_s}{x_r - x_s}$ を取る。$1 \le t \le h$ に対し
$$
c_t(\mu) := p_t(\mu) + \sum_{r=0}^d \mathbf{1}_{t = x_r} \left(p_0(\mu) L_r(0) + \sum_{x = h+1}^\infty p_x(\mu) L_r(x)\right)
$$
と定め、$\alpha_t(\mu) := c_t(\mu) t! / \mu^t$ とおく。任意の次数 $\le d$ 多項式 $Q$ に対し $Q(x) = \sum_{r=0}^d L_r(x) Q(x_r)$ なので、$\sum_{t=1}^h c_t(\mu) Q(t) = \sum_{t=0}^\infty p_t(\mu) Q(t)$ が厳密に成り立ち（絶対収束は下の評価から従う）、$Q(t)=(t)_j$ で $\sum_{t=1}^h c_t(\mu)(t)_j = \mu^j$、すなわち $\alpha$ の第 1 式を得る。
最後に $c_t(\mu)$ の正値性・上下界を示す。$t \notin \{x_0, \dots, x_d\}$ なら $c_t(\mu) = p_t(\mu)$ なので $\alpha_t(\mu) = e^{-\mu}$。$t = x_r = d + r$ に対して：
- **零点の項**: $|L_r(0)| = \binom{d}{r}\binom{2d}{d}\frac{d}{d+r} \le 2^d \cdot 4^d = 8^d$。また $d + r \le 2d < \lambda_{\min} \le \mu$ なので $\frac{p_0(\mu)}{p_{x_r}(\mu)} = \frac{(d+r)!}{\mu^{d+r}} \le (\frac{2d}{\mu})^{d+r} \le (\frac{2d}{32d})^d = 16^{-d}$。積は $\frac{p_0(\mu)|L_r(0)|}{p_{x_r}(\mu)} \le 2^{-d} \le \frac{1}{4}$（$d \ge 2$）。
- **尾部の項**: $x > h > 2d$ で $|L_r(x)| = \frac{1}{r!(d-r)!}\prod_{s\neq r}(x-d-s) \le 2^d \frac{x^d}{d!}$。また $\mu > 2d$ より $p_t(\mu)$ は $0 \le t \le 2d$ で単調増加なので $p_{x_r}(\mu) \ge p_d(\mu) = e^{-\mu}\frac{\mu^d}{d!}$。$x! \ge (x/e)^x$（$e^x \ge x^x/x!$）を用いれば
  $$
  \frac{p_x(\mu)|L_r(x)|}{p_{x_r}(\mu)} \le 2^d \frac{\mu^{x-d} x^d}{x!} \le (2e)^d \left(\frac{e\mu}{x}\right)^{x-d}.
  $$
  $x \ge h + 1 > 6e\Lambda_{\max} \ge 6e\mu$ および $2e < 6$ より上式は $6^{-(x-2d)}$ 以下。$h \ge 16 \cdot 32 d > 2d + 2$ より
  $$
  \sum_{x=h+1}^\infty \frac{p_x(\mu)|L_r(x)|}{p_{x_r}(\mu)} \le \sum_{x=h+1}^\infty 6^{-(x-2d)} = \frac{6^{-(h+1-2d)}}{5/6} < \frac{1}{30} < \frac{1}{4}.
  $$
以上より $|c_{x_r}(\mu) - p_{x_r}(\mu)| \le \frac{1}{2} p_{x_r}(\mu)$、すなわち $\frac{1}{2} e^{-\mu} \le \alpha_{x_r}(\mu) \le \frac{3}{2} e^{-\mu}$。$\square$

---

**補題 2.3（一様 Möbius 反転摂動補題＋ダミー周辺化）.**
$d \ge 2$, $\Lambda_{\max} \ge \lambda_{\min} = 32d$, $h = \lceil 6e\Lambda_{\max} \rceil$ とし、
$$
\delta_1 := \frac{1}{16(\Lambda_{\max} + d) e^{4\Lambda_{\max}}}
$$
とおく。このとき：
- **(A) 下限付き分布**: 任意の $m \ge 1$ と任意の $w = (w_1, \dots, w_m) \in (0, \delta_1]^m$ であって $\Lambda := \sum_{r=1}^m w_r \in [\lambda_{\min}, \Lambda_{\max}]$ を満たすものに対し、$\{A \subseteq [m] : 1 \le |A| \le h\}$ 上の確率分布 $\nu$ であって、全ての $I \subseteq [m],\ 0 \le |I| \le d$ で $\sum_{A \supseteq I} \nu(A) = w_I := \prod_{r \in I} w_r$ を満たすものが存在する。
- **(B) 上限のみ分布**: 任意の $m \ge 0$ と任意の $w = (w_1, \dots, w_m) \in (0, \delta_1]^m$ であって $\sum_{r=1}^m w_r \le \Lambda_{\max}$ を満たすものに対し、$\{A \subseteq [m] : 0 \le |A| \le h\}$ 上の確率分布 $\nu$ であって、全ての $I \subseteq [m],\ 0 \le |I| \le d$ で $\sum_{A \supseteq I} \nu(A) = w_I$ を満たすものが存在する。

**証明.** **(A)**: $\mu = \Lambda$ として補題 2.2 の $\alpha_t = \alpha_t(\Lambda),\ \eta_t = \eta_t(\Lambda)$ を取る。未知スカラー $c$ と $(\beta_J)_{1 \le |J| \le d}$ を用いて
$$
\nu(A) := w_A \bigl(\alpha_{|A|} + c \eta_{|A|} + \mathbf{1}_{|A| \le d} \beta_A\bigr) \qquad (1 \le |A| \le h)
$$
とおく。$I \subseteq [m]$（$0 \le |I| \le d$）に対し $e_k(w^{(I)}) := \sum_{B \subseteq [m]\setminus I,\, |B|=k} w_B$ と定め、
$$
r^{(0)}_I := 1 - \sum_{t=\max(1,|I|)}^h \alpha_t e_{t-|I|}(w^{(I)}), \qquad \rho_I := \sum_{t=\max(1,|I|)}^h \eta_t e_{t-|I|}(w^{(I)})
$$
とおく。$1 \le |I| \le d$ のモーメント一致式 $\sum_{A \supseteq I} \nu(A) = w_I$ を $w_I > 0$ で割ると $\sum_{J \supseteq I,\, |J|\le d} w_{J \setminus I} \beta_J = r^{(0)}_I - c \rho_I$ となる。部分集合束上の厳密な Möbius 反転 $(U^{-1} v)_J = \sum_{K \supseteq J,\, |K|\le d} (-1)^{|K \setminus J|} w_{K \setminus J} v_K$ により $\beta_J = \beta^{(0)}_J - c \beta^{(1)}_J$（$\beta^{(0)} = U^{-1} r^{(0)}$, $\beta^{(1)} = U^{-1} \rho$）が一意に定まる。$I = \varnothing$ の正規化式は $c (\rho_\varnothing - S_1) = r^{(0)}_\varnothing - S_0$（$S_\ell := \sum_{1 \le |J| \le d} w_J \beta^{(\ell)}_J$）となる。

誤差評価：$S_I := \Lambda - \sum_{r \in I} w_r \in [\Lambda - d\delta_1, \Lambda]$ とすると、重複添字の和集合上界より $0 \le \frac{S_I^k}{k!} - e_k(w^{(I)}) \le \frac{S_I^{k-1}}{2(k-2)!}\delta_1$（$k \ge 2$）、また $\frac{\Lambda^k - S_I^k}{k!} \le \frac{d \Lambda^{k-1}}{(k-1)!}\delta_1$（$k \ge 1$）。よって $k = 0, \dots, h$ で足すと
$$
\sum_{k=0}^h \left|e_k(w^{(I)}) - \frac{\Lambda^k}{k!}\right| \le \left(\frac{\Lambda}{2} + d\right) e^\Lambda \delta_1.
$$
補題 2.2 より $\alpha_t \le \frac{3}{2} e^{-\Lambda}$, $|\eta_t| \le 1$ だから、$e^{-\Lambda}$ と $e^\Lambda$ が相殺して $|r^{(0)}_I| \le \frac{3}{2}(\frac{\Lambda}{2}+d)\delta_1$ および $|\rho_I - \delta_{|I|,0}| \le (\frac{\Lambda}{2}+d) e^\Lambda \delta_1$ を得る。次に $\sum_{s=0}^{d-|J|} e_s(w^{(J)}) \le e^\Lambda$ より $|\beta^{(0)}_J| \le \frac{3}{2}(\frac{\Lambda}{2}+d) e^\Lambda \delta_1$, $|\beta^{(1)}_J| \le (\frac{\Lambda}{2}+d) e^{2\Lambda}\delta_1$。さらに $\sum_{k=1}^d e_k(w) \le e^\Lambda$ より $|S_0| \le \frac{3}{2}(\frac{\Lambda}{2}+d) e^{2\Lambda}\delta_1$, $|S_1| \le (\frac{\Lambda}{2}+d) e^{3\Lambda}\delta_1$。
$\delta_1$ の定義より $\rho_\varnothing - S_1 \ge 1 - (\frac{\Lambda}{2}+d)(e^\Lambda + e^{3\Lambda})\delta_1 \ge \frac{7}{8} > \frac{1}{2}$ なので $c$ が一意に定まり、$|c| \le 6(\frac{\Lambda}{2}+d) e^{2\Lambda} \delta_1 \le \frac{1}{16} e^{-\Lambda}$（実は $6(\frac{\Lambda}{2}+d) \le 6(\Lambda_{\max}+d)$、$e^{2\Lambda}/e^{4\Lambda_{\max}} \le e^{-2\Lambda}$ かつ $e^{-\Lambda} < 1/6$ より余裕で成立）、また $|\beta_J| \le |\beta^{(0)}_J| + |c||\beta^{(1)}_J| \le 2(\frac{\Lambda}{2}+d) e^\Lambda \delta_1 \le \frac{1}{8} e^{-\Lambda}$。よって全ての $1 \le |A| \le h$ で
$$
\frac{\nu(A)}{w_A} \ge \frac{1}{2} e^{-\Lambda} - \frac{1}{16} e^{-\Lambda} - \frac{1}{8} e^{-\Lambda} = \frac{5}{16} e^{-\Lambda} > 0.
$$
**(B)**: $s := \Lambda_{\max} - \sum_{r=1}^m w_r \ge 0$ とする。$s = 0$ なら (A) を直接適用すればよい。$s > 0$ なら整数 $m_{\mathrm{dum}} \ge \lceil s / \delta_1 \rceil$ を取り、各重み $w_{\mathrm{dum}} := s / m_{\mathrm{dum}} \in (0, \delta_1]$ のダミー変数を $m_{\mathrm{dum}}$ 個追加すると総和は厳密に $\Lambda_{\max}$ になる。これに (A) を適用して得た分布を元の $[m]$ に周辺化すれば、支持は $\{A \cap [m] : 1 \le |A| \le h\} \subseteq \{0 \le |A'| \le h\}$、かつ $[m]$ 上の $d$ 次までの全周辺は保存される。$\square$

*(注：補題 2.3 (A) は、補題 2.2 の解析的 $\alpha_t$ の代わりに、任意の固定 $(d, h, \lambda)$ で厳密正の有理証明書 $\alpha_1, \dots, \alpha_h > 0$ を差し替えても、$\delta_1$ を十分小さくとればそのまま成立する。)*

### 2.3 主定理 E18-A（遅延開始での線形段数壁）と E18-B（開始 $M=1$ からの壁）

$a_k := \binom{2k}{k} 4^{-k}$ ($k \ge 0$) とおく。母関数恒等式 $(\sum_{k=0}^\infty a_k z^k)^2 = (1-z)^{-1}$ より全ての $m \ge 0$ で $\sum_{k=0}^m a_k a_{m-k} = 1$。また $k=0$ で $1\cdot a_0^2=1$、$\frac{(2k+3)a_{k+1}^2}{(2k+1)a_k^2} = \frac{4k^2+8k+3}{4k^2+8k+4} < 1$ より全ての $k \ge 0$ で初等的に $a_k \le (2k+1)^{-1/2}$ であり、$\sum_{k=0}^L a_k \le 1 + \int_0^L (2t+1)^{-1/2}\,dt = \sqrt{2L+1}$ が成り立つ。

**定理 E18-A（遅延開始 $M \ge M_0(d)$ での線形段数壁）.**
任意の整数 $d \ge 2$ に対し、$K(d) := 2\lceil 6e (44 d + 1)\rceil + 1$（全ての $d \ge 2$ で $K(d) \le 1456 d + 1$）および明示定数 $M_0(d)$ が存在し、全ての $K \ge K(d)$、全ての $M \ge M_0(d)$、および**全ての $N \ge M$** に対し、全距離 $d$ 点 GE5、Sherali–Adams 第 $d$ 段、および Lasserre / Putinar SOS 第 $t = \lfloor d/2 \rfloor$ 段（終端超過上限 $R_n \le K,\ N < n \le 2N$ 付き）が全て可行である。さらに $E_0 = x_n$ 統合＋厳密有理証明書により、小次数の許容上限は次まで下がる：

| 共有次数 $d$ | 対応する Lasserre / SOS 段数 $t = \lfloor d/2 \rfloor$（次数 $2t$） | 厳密有理証明書による証明書の $h$ | 全長可行が証明された上限 $K = 2h + 1$ |
|---:|---:|---:|---:|
| 3 | $t = 1$（2 次 SOS） | 5 | **11** |
| 4, 5 | **$t = 2$（4 次 SOS）** | 8 | **17** |
| 6, 7 | **$t = 3$（6 次 SOS）** | 12 | **25** |
| 8 | **$t = 4$（8 次 SOS）** | 15 | **31** |

**証明.** 補題 2.2・2.3 を $\lambda_{\min} = 32 d$, $\Lambda_{\max} = 44 d + 1$ で適用し、$\delta_1 = \delta_1(d) \in (0, 1)$ を得る。$\lambda_0 = 44 d$ とし、整数 $L \ge 1$ を $\sqrt{2\lambda_0} a_{L+1} \le \delta_1$（例：$L \ge \max\{32,\lceil\lambda_0 / \delta_1^2\rceil\}$）となるよう選ぶ。大域確率を $p_i := \sqrt{2\lambda_0} a_{i+L} \in (0, \delta_1]$ ($i \ge 1$) と定め、$M_0(d) := 64 L$ とおく。
任意の標的 $n \ge 1$ に対し、ブロックを $P_0 = \{n\}$（重み $w_0 = p_n \le \delta_1$）と $P_r = \{r, n-r\}$（$1 \le r \le m_n$, 重み $w_r = p_r p_{n-r} \le \delta_1^2 \le \delta_1$）に取り、残余集合に $n/2$（偶数時）と $j > n$ を置く。これらは互いに素である。$S_n := \sum_{i=1}^{n-1} p_i p_{n-i} = 2\lambda_0(1 - 2\sum_{k=0}^L a_k a_{n+2L-k}) \le 2\lambda_0$ より、ブロック重み和 $\widehat{\Lambda}_n := p_n + \frac{1}{2}(S_n - \mathbf{1}_{2\mid n} p_{n/2}^2)$ は全ての $n \ge 1$ で $\widehat{\Lambda}_n \le \lambda_0 + \delta_1 < 44 d + 1 = \Lambda_{\max}$。さらに $n \ge 64 L$ では
$$
2\sum_{k=0}^L a_k a_{n+2L-k} \le 2 a_{n+L} \sum_{k=0}^L a_k \le \frac{2\sqrt{2L+1}}{\sqrt{2(n+L)+1}} \le \frac{2\sqrt{2L+1}}{\sqrt{130L+1}} < \frac{1}{4}
$$
なので、$\widehat{\Lambda}_n \ge \frac{3}{4}\lambda_0 - \frac{1}{2}\delta_1^2 = 33 d - \frac{1}{2}\delta_1^2 \ge 32 d = \lambda_{\min}$。
よって $n \ge M \ge M_0(d)$ には補題 2.3 (A) を適用して $1 \le E_0 + \sum_{r=1}^{m_n} E_r \le h$、すなわち $2 \le R_n(x) \le 2h + 1 \le K$ を得る。$1 \le n < M$（および $N < n \le 2N$ のときは $[1,N]$ 内のブロックに制限したもの）には補題 2.3 (B) を適用して $0 \le R_n(x) \le 2h + 1 \le K$ を得る。補題 2.1 より全 $d$ 点 GE5・Sherali–Adams 第 $d$ 段・Lasserre 第 $t = \lfloor d/2 \rfloor$ 段の可行性が従う。
小次数の表については、$\lambda = 23/10, 17/5, 16/5, 24/5, 22/5, 53/10$ に対する厳密正の有理証明書 $\alpha_t$ を `verify_e18_wall.py` で構成・厳密有理検算した。この固定 $\lambda$ を用いる場合は $M_0$ を $2\sum_{k=0}^L a_k a_{n+2L-k} \le \delta_1$ となるよう十分大きく（$M_0 \gg L / \delta_1^2$）取れば、全 $n \ge M_0$ で $\widehat{\Lambda}_n \in [\lambda - \delta_1, \lambda + \delta_1]$ となり補題 2.3 と同一の評価が通る。$\square$

---

**定理 E18-B（開始 $M = 1$ からの全段数壁）.**
任意の整数 $d \ge 2$ に対し、明示的な有限定数 $K_1(d) < \infty$ が存在し、**被覆開始 $M = 1$**、全ての $K \ge K_1(d)$、および**全ての $N \ge 1$** に対して、全距離 $d$ 点 GE5、Sherali–Adams 第 $d$ 段、および Lasserre / Putinar SOS 第 $t = \lfloor d/2 \rfloor$ 段（終端超過上限 $R_n \le K,\ N < n \le 2N$ 付き）が全て可行である。

**証明.** $\lambda_{\min} := 32 d$, $\lambda_0 := 44 d$, $\Lambda_{\max} := \lambda_0 + 12\sqrt{\lambda_0}$, $h := \lceil 6e\Lambda_{\max} \rceil$ とおく（いずれも $L$ に無関係）。補題 2.2・2.3 より定数 $\delta_1 = \delta_1(d) \in (0, 1/2)$ が決まる。次に整数 $L \ge 1$ を $\sqrt{2\lambda_0} a_{L+1} \le \delta_1$ となるよう固定し、$M_0 := 64 L$, $s := \lceil \sqrt{M_0} \rceil = \lceil 8\sqrt{L} \rceil$ とする。決定的な平方根ブロック基底
$$
B_s := \{0, 1, \dots, s-1\} \cup \{s, 2s, \dots, s^2\}
$$
を取る。任意の $n \in [0, s^2 + s - 1] \supseteq [0, M_0]$ は $n = q s + r$ ($0 \le q \le s,\ 0 \le r < s$) と書けるので $1 \le r_{B_s}(n)$。また $a+b=n$ の順序対は、両端が $\{0,\dots,s-1\}$ なら高々 $s$ 個（$n \le 2s-2$）、両端が $\{s,\dots,s^2\}$ なら高々 $s$ 個（$n \ge 2s$、前者と排反）、片方ずつなら高々 $2$ 個なので、全ての $n \ge 0$ で $r_{B_s}(n) \le s + 2$ である。
大域確率を $q_i := 1$（$i \in B_s$）、$q_i := p_i := \sqrt{2\lambda_0} a_{i+L} \in (0, \delta_1]$（$i \in \mathbb{N} \setminus B_s$）と定め、$K_1(d) := s + 2 + 2h + 1$ とおく。任意の標的 $n \ge 1$ に対し、$[1, n] \setminus B_s$ を次の互いに素なブロックに分割する：
- 単点ブロック $U_n := \{j \in [1, n] \setminus B_s : n - j \in B_s\}$（各重み $p_j \le \delta_1$）；
- 対ブロック $P_n := \{\{r, n-r\} : 1 \le r < n/2,\ r \notin B_s,\ n-r \notin B_s\}$（各重み $p_r p_{n-r} \le \delta_1^2 \le \delta_1$）；
- 残余対角（偶数 $n$ で $n/2 \notin B_s$ のとき $\{n/2\}$）。

どの $j \in [1, n] \setminus B_s$ も和 $n$ の相手は $n - j$ ただ一つなので、$U_n$、$P_n$、対角は厳密に互いに素であり、
$$
R_n(x) = r_{B_s}(n) + \mathbf{1}_{2\mid n,\, n/2 \notin B_s} x_{n/2} + 2\left(\sum_{j \in U_n} x_j + \sum_{\{r,n-r\} \in P_n} x_r x_{n-r}\right).
$$
ブロック重み和 $\widetilde{\Lambda}_n := \sum_{j \in U_n} p_j + \sum_{\{r,n-r\} \in P_n} p_r p_{n-r}$ を評価する。
- **上界（全 $n \ge 1$）**: $p_j \le \sqrt{\lambda_0 / (j + L)}$ かつ $s \le 9\sqrt{L}$ より、
  $$
  \sum_{a \in B_s,\, a < n} p_{n-a} \le \sum_{a=0}^{s-1} \sqrt{\frac{\lambda_0}{L}} + \left(\sqrt{\frac{\lambda_0}{L}} + \sum_{m=1}^{s-1} \sqrt{\frac{\lambda_0}{m s}}\right) \le (9 + 1 + 2)\sqrt{\lambda_0} = 12\sqrt{\lambda_0}.
  $$
  よって $\widetilde{\Lambda}_n \le \frac{1}{2} S_n + 12\sqrt{\lambda_0} \le \lambda_0 + 12\sqrt{\lambda_0} = \Lambda_{\max}$。
- **場合 1（$r_{B_s}(n) \ge 1$；全 $1 \le n \le M_0$ を含む）**: 補題 2.3 (B) を $U_n \cup P_n$ に適用すると、全ての原子で $1 \le r_{B_s}(n) \le R_n(x) \le s + 2 + 1 + 2h = K_1(d)$。
- **場合 2（$r_{B_s}(n) = 0$；必然的に $n > M_0 = 64 L$）**: $B_s$ 内の二元和が $n$ に一致しないので、$1 \le r < n/2$ の各対 $\{r, n-r\}$ は $P_n$ に入るか（重み $p_r p_{n-r}$）、ちょうど片方が $B_s$ に入り残りが $U_n$ に入る（重み $p_{\text{外}} \ge p_r p_{n-r}$）。よって $\widetilde{\Lambda}_n \ge \frac{1}{2}(S_n - \mathbf{1}_{2\mid n} p_{n/2}^2) \ge 32 d = \lambda_{\min}$。補題 2.3 (A) を $U_n \cup P_n$ に適用すると、全ての原子で $2 \le R_n(x) \le 1 + 2h < K_1(d)$。
- 終端超過標的 $N < n \le 2N$ では $[1, N]$ 内のブロックに制限し補題 2.3 (B) を適用すれば $0 \le R_n(x) \le K_1(d)$。

補題 2.1 より全 $d$ 点 GE5・Sherali–Adams 第 $d$ 段・Lasserre 第 $t = \lfloor d/2 \rfloor$ 段の $M = 1$ 全長可行性が従う。$\square$
