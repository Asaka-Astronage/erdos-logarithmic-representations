# Infinitely many large ordered counts in asymptotic bases of order three or higher

For an integer $h\ge3$, let $A\subseteq\mathbb N_0$ be a set such that all sufficiently large integers are sums of exactly $h$ elements of $A$. Write $r_h(n)$ for the number of ordered representations. Repeated summands are allowed.

For every $N$, some $n\ge N$ has $r_h(n)\ge L_h$, where, with $a=h!$,

$$
L_h=a\left\lceil\left(1+\sqrt{((h-1)!)^{(h-1)/(h-2)}/a}\right)^2\right\rceil .
$$

In particular $L_3=24$ and $L_4=96$. The multiplier is 4 for $3\le h\le6$ and 3 for $7\le h\le10$. These thresholds are lower bounds on infinitely-often counts. Their optimality is open. The proof uses a bound on the moment at order $h-1$ with the same angular weight as the moments at orders $1$ and $h$.

A subsequent written proof gives at least $4h!$ ordered representations for arbitrarily large targets for every $h\ge3$. Its four underlying $h$-element subsets can avoid any prescribed finite set of summands. [Stronger written proof](HIGHER-ORDER-FOUR-REPRESENTATIONS.md)

## Prior work

Theorem 1.2 of Cao-Labora, Rué and Spiegel implies infinitely many counts of at least $2h!$. An eventual cap below $2h!$ and eventual coverage would give exactly one strictly increasing representation at all targets outside a set of density zero. Indeed, under a uniform bound, $A(x)=O(x^{1/h})$ and the number of targets through $x$ admitting a repeated summand is $O_h(A(x)^{h-1})$. The strictly increasing count stays bounded on exceptional targets, so its mean squared deviation from one would tend to zero, which contradicts their theorem. The surveyed sources contain closely related moment methods. The priority of the new thresholds is uncertain, and human expert review is pending. [Cao-Labora–Rué–Spiegel](https://arxiv.org/abs/1911.12313) · [Erdős–Nathanson, general-order context](https://combinatorica.hu/~p_erdos/1987-25.pdf)

## Lean proof

The project contains 13 source modules. The author rebuilt them from an empty output directory and replayed each with *leanchecker*. The general theorem *ETGeneral.arbitrarily_large*, the tail inequality and the order-four corollary use the standard axioms *propext*, *Classical.choice* and *Quot.sound*. [Lean project](et-higher-order-lower-bounds.zip)

With Elan installed run:

~~~sh
unzip et-higher-order-lower-bounds.zip
cd et-higher-order-lower-bounds
lake exe cache get
sh check.sh --fresh
~~~

## 証明（日本語）

$A(x)=\#(A\cap[0,x])$、$f(z)=\sum_{a\in A}z^a$ とする。$1\le r_h(n)\le K$ が十分大きい $n$ で成立すると仮定する。$a=h!$ と $L=a\lfloor K/a\rfloor$ と置くと、次の不等式を示せば上の閾値が従う。

$$
L\ge a,\qquad (\sqrt L-\sqrt a)^2\ge ((h-1)!)^{(h-1)/(h-2)}.
$$

$K_0=\sup_n r_h(n)<\infty$、$k=h-1$。$A(x)^h\le\sum_{n\le hx}r_h(n)=O(x+1)$。同じ元を二つ以上含む h 項表現を持つ $n\le x$ は $O_h(A(x)^{h-1})=o(x)$ 個。残る末尾の水準は $a,2a,\ldots,L$。従って $L\ge a$。$r=e^{-1/(2N)},\ S=N^{-1/h}f(r^2),\ M=S^h=N^{-1}\sum r_h(n)r^{2n}$ と置くと $a-o(1)\le M\le L+o(1)$。有限初項と例外の Abel 重みは零に行く。

円周上で $X(\theta)=N^{-1/(2h)} f(re^{i\theta})$、$D_H(w)=H^{-1}\sum_{j=0}^{H-1}w^j$、$W_H=1-|D_H|^2$。以下 $N\to\infty$ を先、H をあとに取る。$\int W_H|X|^2\le S$ は Parseval による。$a\le r_h\le L$ の有効水準では $r_h^2\le(a+L)r_h-aL$。上側の角度モーメントから除くエネルギーには、解析関数 $D_H(w)f(rw)^h$ の w=r での Cauchy–Schwarz 評価を使う。
$$
 N^{-1}\int |D_H f(re^{i\theta})^h|^2\,d\theta
 \ge N^{-1}(1-r^2)D_H(r)^2 f(r^2)^{2h}=M^2+o_H(1).
$$
全ての角度積分は正規化 Haar。従って $\int W_H|X|^{2h}\le(a+L)M-aL-M^2+o_H(1)$。

ここで低い次数 k の側が特有の情報を与える。$r_k(n)$ には任意の固定元を付け足せるので一様有界。さらに任意の n,H に対し
$$
 |A\cap[0,H]|\!\sum_{|j|<H}r_k(n+j)\le
   \sum_{n-H\le l\le n+2H}r_h(l)\le(3H+1)K_0 .
$$
負添字では零とした。左に数えた順序 k 項に末尾の元を足す単射が理由である。したがって k 項でのフィルター損失は $o_{H\to\infty}(1)S^k$ に抑えられる。詳しくは、$\int |D_H|^2 |X|^{2k}$ は係数 $\kappa_j\le1/H$ による $N^{-k/h}\sum_n r_k(n)r_k(n+j)r^{2n+j}$ の和。$r^j\le e^{H/(2N)}$ と上の局所和から、これは $e^{H/(2N)}(3+1/H)K_0 S^k/|A\cap[0,H]|$ 以下。

全角度での $2k$ 次は、相異なる元からなる表現があれば $r_k(n)\ge k!$ であることを使う。反復元を持つ順序 k 項の個数を $t_k(n)$ とすれば $r_k(n)^2\ge k!(r_k(n)-t_k(n))$。その Abel 誤差は $\sum_n t_k(n)r^{2n}\le {k\choose2}f(r^4)f(r^2)^{k-2}=o(f(r^2)^k)$。以上から
$$
 \int W_H|X|^{2k}\ge(k!-\varepsilon_H-o_H(1))S^k,\qquad \varepsilon_H\to0.
$$
同じ測度 $W_H d\theta$ に対する Hölder 補間で、左辺は
$(\int W_H|X|^2)^{1/(h-1)}(\int W_H|X|^{2h})^{(h-2)/(h-1)}$ 以下。従って h 次側の下界を M で割ると、順に極限を取って (1) の右辺が残る。一方、先の上界を M で割った $a+L-M-aL/M$ は $(\sqrt L-\sqrt a)^2$ 以下。これで (1) を得る。尺度平均も SDP もこの証明には要らない。
