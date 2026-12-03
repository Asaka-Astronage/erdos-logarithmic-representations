# 桁上がりの分解・解析的上界・短差の平均

$r_1$ は対角を含む順序付き表示数。第1命題は有限恒等式。第2・3命題は仮定した表示上限の必要条件である。

**命題 E1.1.** 任意の整数 $B \ge 2, d \ge 1$ と $A \subseteq \{0, 1, \dots, B^d - 1\}$ に対し、各 $a = \sum_{j=0}^{d-1} a_j B^j$（$a_j \in \{0, \dots, B-1\}$）を $\vec{a} = (a_0, \dots, a_{d-1}) \in \mathbb{N}_0^d$ に移す写像の像を $\widetilde{A} \subseteq \mathbb{N}_0^d$ とする。任意の $n = \sum_{j=0}^{d-1} n_j B^j \in [0, B^d)$ に対し、$c_0 := c_d := 0$、$\Delta_B(\vec{c}) := (c_1 B - c_0, c_2 B - c_1, \dots, c_d B - c_{d-1}) \in \mathbb{Z}^d$ とおくと、
$$r_1(A, n) = \sum_{\vec{c} \in \{0, 1\}^{d-1}} r_1\bigl(\widetilde{A},\, \vec{n} + \Delta_B(\vec{c})\bigr)$$
が成り立つ（ここで $\vec{n} + \Delta_B(\vec{c})$ が負成分を持つ項は $\widetilde{A} \subseteq \mathbb{N}_0^d$ より自動的に $0$）。

**証明.** 任意の $(a, b) \in A^2$ が $a + b = n$ を満たすとする。桁上がり列 $c_0 = 0$、$c_{j+1} := \lfloor (a_j + b_j + c_j)/B \rfloor$（$0 \le j \le d-1$）を帰納的に定めると、$a_j, b_j \le B-1$ より帰納法で $c_j \in \{0, 1\}$ かつ $a_j + b_j + c_j = n_j + c_{j+1} B$ を満たす。さらに $a + b = n < B^d$ より最上位の桁上がりは $c_d = 0$。したがって $\vec{a} + \vec{b} = \vec{n} + \Delta_B(\vec{c})$ が $\mathbb{N}_0^d$ で成り立つ。
逆に、ある $\vec{c} \in \{0, 1\}^{d-1}$（$c_0 = c_d = 0$）と $(\vec{a}, \vec{b}) \in \widetilde{A}^2$ が $\vec{a} + \vec{b} = \vec{n} + \Delta_B(\vec{c})$ を満たせば、$\sum_{j=0}^{d-1} (a_j + b_j) B^j = \sum_{j=0}^{d-1} (n_j + c_{j+1} B - c_j) B^j = n + c_d B^d - c_0 = n$（望遠鏡和）より $a + b = n$。また $\vec{c}$ は $(a, b)$ から $a_j + b_j + c_j = n_j + c_{j+1} B$ により一意に定まるため、異なる $\vec{c}$ は互いに素な $(a, b)$ を数える。$\square$

**命題 E2.1.** $A \subseteq \mathbb{N}_0$ が $0 \in A$ および十分大きいすべての $n \ge n_0$ で $1 \le r_1(A, n) \le K$ を満たすとする。$f_A(z) = \sum_{a \in A} z^a$、$F_A(z) = f_A(z)^2$（$z \in \mathbb{D}$）とおき、$n_f(t)$ を $|z| \le t$ 内の $f_A$ のゼロ点個数（重複度込み）、$N_f(r) := \int_0^r \frac{n_f(t)}{t}\,dt$ とおく。このとき：
1. $F_A(z)$ の $\mathbb{D}$ 内のすべてのゼロ点は偶数重複度を持ち、$\partial \mathbb{D}$ は $f_A(z)$ の自然境界である。
2. $r \to 1^-$ において
   $$0 \le N_f(r) \le \frac{1}{4}\log\frac{1}{1 - r} + \frac{1}{4}\log\frac{K}{2} + o(1), \qquad \frac{\|F_A\|_{L^2(r)}}{\|F_A\|_{L^1(r)}} \le \sqrt{K} + o(1)$$
   が成り立つ（ここで $\|F_A\|_{L^p(r)} := \bigl(\frac{1}{2\pi}\int_{-\pi}^{\pi} |F_A(r e^{i\theta})|^p\,d\theta\bigr)^{1/p}$）。

**証明.**
(1) $F_A = f_A^2$ より $F_A$ の各ゼロ点の重複度は $f_A$ の重複度の 2 倍（偶数）。また $f_A \in \{0, 1\}[[z]]$ に対して Pólya–Carlson の定理より、$\partial \mathbb{D}$ が自然境界でなければ $f_A(z)$ は有理関数であり、$0/1$ 係数ゆえ $A$ は最終的に周期的となる。最終的に含まれる一つの剰余類を自分と足すと、その和の剰余類に沿って $r_1(A,n)\gg n$ となり $r_1 \le K$ に反するため、$\partial \mathbb{D}$ は自然境界である。

(2) $f_A(0) = 1$ より Jensen の公式から $N_f(r) = \frac{1}{2\pi}\int_{-\pi}^{\pi} \log|f_A(r e^{i\theta})|\,d\theta \ge 0$。$\log$ の凹性（Jensen の不等式）と Parseval の等式より
$$N_f(r) = \frac{1}{2}\cdot\frac{1}{2\pi}\int_{-\pi}^{\pi} \log\bigl(|f_A(r e^{i\theta})|^2\bigr)\,d\theta \le \frac{1}{2}\log\left(\frac{1}{2\pi}\int_{-\pi}^{\pi} |f_A(r e^{i\theta})|^2\,d\theta\right) = \frac{1}{2}\log f_A(r^2).$$
一方 $f_A(r^2)^2 = \sum_{n=0}^\infty r_1(A, n) r^{2n} \le \frac{K}{1-r^2} + O(1)$ なので、両辺の対数を $1/4$ 倍して $N_f(r) \le \frac{1}{4}\log\frac{1}{1-r} + \frac{1}{4}\log\frac{K}{2} + o(1)$ を得る。
さらに Parseval より $\|F_A\|_{L^1(r)} = f_A(r^2)$、および
$$\|F_A\|_{L^2(r)}^2 = \sum_{n=0}^\infty r_1(A, n)^2 r^{2n} \le K \sum_{n=n_0}^\infty r_1(A, n) r^{2n} + O(1) \le K f_A(r^2)^2 + O(1).$$
$r \to 1^-$ で $f_A(r^2) \ge (1-r^2)^{-1/2} - O(1) \to \infty$ より両辺の平方根を $\|F_A\|_{L^1(r)} = f_A(r^2)$ で割って $\|F_A\|_{L^2(r)}/\|F_A\|_{L^1(r)} \le \sqrt{K} + o(1)$ を得る。$\square$

**命題 E3.1.** $A \subseteq \mathbb{N}_0$ が漸近 2 次基底であり、すべての $n \ge n_0$ で $1 \le r_1(A, n) \le K$ を満たすとする。$R := 8K$、$A_N := A \cap [0, N]$、$r_{A_N - A_N}(d) := |\{(a, b) \in A_N^2 : b - a = d\}|$ とおく。このとき、$A$ のみに依存する定数 $M_0 = M_0(K, n_0)$ が存在し、すべての整数 $M, N$（$M_0 \le M \le N/R$）に対し、
$$\sum_{d = 1}^{M - 1} r_{A_N - A_N}(d) \ge 0.405\, M \left\lfloor \log_{8K}\!\left(\frac{N}{M}\right)\right\rfloor - \sqrt{\frac{K N}{2}} - O_{K,n_0}(1)$$
が成り立つ。特に $M = \lfloor \sqrt{N} \rfloor$ とすれば $\frac{1}{M}\sum_{d=1}^{M-1} r_{A_N - A_N}(d) \ge \frac{0.20}{\log(8K)} \log N - O_{K,n_0}(1) \to \infty$。

**証明.** 任意の $x \ge n_0$ に対し、$[n_0, x] \subseteq A_x + A_x$ より $\frac{|A_x|(|A_x|+1)}{2} \ge x - n_0 + 1$、ゆえに $|A_x| \ge \sqrt{2x} - C_0$（$C_0 = C_0(n_0)$）。一方、$\sum_{n=0}^{2x} r_1(A_x, n) = |A_x|^2$ かつ $r_1(A_x, n) \le K$（$n \ge n_0$）より $|A_x|^2 \le 2 K x + C_1$、ゆえに $|A_x| \le \sqrt{2 K x} + C_1'$（$C_1' = C_1'(K, n_0)$）。

$J := \lfloor \log_R(N/M) \rfloor$ とし、互いに素なブロック $I_j := [M R^j,\, M R^{j+1})$（$0 \le j \le J-1$）を取る。各 $j \ge 0$ について $R = 8K$ を用いると
$$|A \cap I_j| = |A_{M R^{j+1}-1}| - |A_{M R^j-1}| \ge \bigl(\sqrt{2R} - \sqrt{2K}\bigr)\sqrt{M R^j} - (C_0 + C_1' + 2) = \frac{4-\sqrt{2}}{2\sqrt{2}}\sqrt{M R^{j+1}} - C_2.$$
$\frac{4-\sqrt{2}}{2\sqrt{2}} > 0.914$ ゆえ、$M_0$ を $0.014\sqrt{M_0 R} \ge C_2$ かつ $M_0 \ge n_0$ となるように選べば、すべての $j \ge 0$ で $|A \cap I_j| \ge 0.90 \sqrt{M R^{j+1}}$ が誤差項なしで成り立つ。

次に各 $I_j$（長さ $(R-1) M R^j$）を長さ $M$ の互いに素な $L_j := (R-1) R^j$ 個の連続窓 $W$ に分割する。同一窓 $W$ 内の任意の 2 元は差が $1 \le b - a \le M - 1$ であり、異なる $j$ のブロック $I_j$ は互いに素なので、凸関数 $t \mapsto \frac{t(t-1)}{2}$ に対する Jensen の不等式より
$$\sum_{d = 1}^{M - 1} r_{(A \cap I_j) - (A \cap I_j)}(d) \ge \sum_{W \subset I_j} \frac{|A \cap W|(|A \cap W| - 1)}{2} \ge \frac{|A \cap I_j|^2}{2 L_j} - \frac{|A \cap I_j|}{2}.$$
ここで $\frac{|A \cap I_j|^2}{2 L_j} \ge \frac{0.81\, M R^{j+1}}{2(R-1) R^j} = \frac{0.81 R}{2(R-1)} M > 0.405 M$。すべての $j = 0, \dots, J-1$ にわたり足し合わせると、$\sum_{j=0}^{J-1} |A \cap I_j| \le |A_N| \le \sqrt{2 K N} + O_{K,n_0}(1)$ ゆえ
$$\sum_{d = 1}^{M - 1} r_{A_N - A_N}(d) \ge 0.405\, M J - \sqrt{\frac{K N}{2}} - O_{K,n_0}(1)$$
を得る。$M = \lfloor \sqrt{N} \rfloor$ のとき $J = \frac{\log N}{2\log(8K)} - O(1)$ かつ $\frac{\sqrt{KN/2}}{M} = O_{K,n_0}(1)$ より結論が従う。$\square$
