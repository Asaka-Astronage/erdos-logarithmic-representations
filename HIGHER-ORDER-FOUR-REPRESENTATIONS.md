# Four distinct-term representations in every higher-order asymptotic additive basis

Fix an integer $h\ge3$. Let $A\subseteq\mathbb N_0$ represent all sufficiently large integers as sums of $h$ elements, with repetition allowed. For every finite set $B$, infinitely many integers are each the sum of at least four different $h$-element subsets of $A\setminus B$. Each subset uses distinct summands. Two of the four subsets may intersect. Consequently the ordered representation count is at least $4h!$ infinitely often.

The proof establishes two bounds on an angular moment of the generating function. In a product with signed exponents, permutations of a single $h$-element subset contribute to the difference of two squared norms, except for the permutations that preserve the positive and negative classes separately. The note also gives a second proof using adjacent moments. This strengthens the earlier Lean-certified threshold for higher orders. The stronger result is a written proof and has not been formalized in Lean. Human expert review is pending. [Earlier Lean development](HIGHER-ORDER-LOWER-BOUNDS.md)

## Related work

Cao-Labora, Rué and Spiegel's Theorem 1.2 gives nonvanishing mean-square deviation of the strictly increasing representation count from any positive constant. As explained in the earlier note, it yields a lower bound of $2h!$ infinitely often for ordered counts. Their use of angular smoothing and moments is a methodological precedent. Erdős and Nathanson discuss the general unboundedness question, which remains open. In a separate line, Erdős's partition theorems use disjoint representations to obtain partitions of bases. Here the four subsets need only be different. Priority is unconfirmed. [Cao-Labora, Rué and Spiegel](https://arxiv.org/abs/1911.12313) · [Erdős and Nathanson](https://combinatorica.hu/~p_erdos/1987-25.pdf) · [Erdős, *Partitions of additive bases*](https://old.renyi.hu/~p_erdos/1988-25.pdf)

The permutation table can be reproduced with Python 3 by running `python3 -B check_four_representation_permutations.py`. [Finite permutation check](check_four_representation_permutations.py)

## 証明（日本語）

**定理．** 整数 $h\ge3$ を固定し、$A\subseteq\mathbb N_0$ を漸近 $h$ 次基底とする。すなわち、十分大きいすべての非負整数は、反復を許して $A$ のちょうど $h$ 個の元の和に書ける。任意の有限集合 $B$ に対し、和が同じ $n$ である $A\setminus B$ の相異なる $h$ 元部分集合が少なくとも四つ存在するような $n$ は無限にある。従って、順序つき・反復可の表現数 $r_h(n)$ について $r_h(n)\ge4h!$ が無限回成り立つ。

## 1　有限集合を除いた後の表現数

$D\subseteq\mathbb N_0$ に対し、$r_{j,D}(n)$ は和が $n$ である $D^j$ の順序つき組の個数、$u_{j,D}(n)$ は和が $n$ である $D$ の $j$ 元部分集合の個数とする。各部分集合は $j!$ 個の順序を与え、差 $r_{j,D}(n)-j!u_{j,D}(n)$ は反復を含む順序つき組の個数に等しい。定理の $r_h$ は $r_{h,A}$ である。四つの部分集合はそれぞれの内部で元が相異なり、集合どうしは元を共有してよい。

以下 $D=A\setminus B$ とし、$u_j=u_{j,D}$ と略記する。ある整数 $g\ge1$ に対し、十分大きい $n$ で $u_h(n)\le g$ と仮定する。定理の否定からは $g=3$ と取れるので、この値を排除すればよい。各 $u_h(n)$ は有限だから $H=\sup_n u_h(n)<\infty$ である。$D(x)=|D\cap[0,x]|$ と置くと
$$
 \binom{D(x)}h\le\sum_{n\le hx}u_h(n)\le H(\lfloor hx\rfloor+1).
$$
従って $D(x)=O((1+x)^{1/h})$ であり、$A(x)=|A\cap[0,x]|\le D(x)+|B|$ も同じ上界を満たす。

$n\le x$ の表現に現れる元はすべて $[0,x]$ に属する。二位置に同じ元を使う和は、その二位置と残りの自由な値を指定すれば数えられるので、高々 $\binom h2 A(x)^{h-1}$ 個である。$B$ の元を使う和も、その位置と値を固定すれば高々 $h|B|A(x)^{h-1}$ 個である。合わせて $O((1+x)^{1-1/h})=o(x)$ 個であり、その外では $A$ の基底性により、十分大きい $n$ に対して $D$ の $h$ 元部分集合による表現がある。これで
$$
 1\le u_h(n)\le g \qquad\text{が自然密度 }1\text{ で成り立つ。}
 \tag{1}
$$

$D$ は無限集合である（有限集合 $A$ の $h$ 項和は有界である）。$1\le j<h$ に対し、$D$ の中に互いに素な $h-j$ 元集合 $C_1,\ldots,C_{j+1}$ を固定する。和 $n$ のどの $j$ 元集合 $U$ も、少なくとも一つの $C_i$ と交わらない。その最初の $i$ を選んで $U\cup C_i$ に移すと、$i$ ごとに単射で、像の和は $n+\sum_{c\in C_i}c$ である。従って $\sup_n u_j(n)\le(j+1)H$ となる。

## 2　反復表現の二乗平均

$0<r<1$、$z=re^{i\theta}$ とし、
$$
 f(z)=\sum_{v\in D}z^v,\qquad U_j(z)=\sum_{n\ge0}u_j(n)z^n,\qquad
 F=f(r^2),\qquad X(\theta)=f(z)/\sqrt F
$$
と置く。円周 $\mathbb T$ 上の積分とノルムには $d\theta/(2\pi)$ を使う。以下の $o(1)$ は $h,A,B,g$ を固定して $r\uparrow1$ としたもので、$D$ が無限なので $F\to\infty$ である。使う級数は各 $r<1$ で絶対収束する。

(1) の例外には多数の反復表現が集中し得る。その寄与を扱うため、各 $1\le j\le h$ について次の二式を同時に示す。
$$
 \|f(re^{i\theta})\|_{2j}=O(\sqrt F),\qquad
 \|f(z)^j-j!U_j(z)\|_2=O(F^{(j-1)/2}).
 \tag{15}
$$
$j=1$ では Parseval の等式により $\|f\|_2^2=F$ であり、第二式の差は零である。帰納段階ではまず
$$
 \|U_j(z)\|_2^2=\sum_n u_j(n)^2 r^{2n}
 \le(\sup_n u_j(n))U_j(r^2)\le(\sup_n u_j(n))F^j/j!
$$
を得る。次に $f(z)^j-j!U_j(z)$ を、二位置の値が等しいという事象の和集合として包除展開する。選んだ等式で結ばれる位置をまとめると、孤立位置も含めた各ブロックの大きさ $e_1,\ldots,e_d$ は正で和が $j$、少なくとも一つの等式があるから $d<j$ である。対応する項は $\prod_{i=1}^d f(z^{e_i})$ である。Hölder の不等式でその $L^2$ ノルムは各因子の $L^{2d}$ ノルムの積以下となる。角度の整数倍は円周の確率測度を保つので、次数 $d$ の帰納仮定を半径 $r^{e_i}$ に適用すれば、各因子のノルムは $O(\sqrt{f(r^{2e_i})})=O(\sqrt F)$。従って積は $O(F^{d/2})$、有限個の包除項を足して (15) の第二式を得る。これと $U_j$ の評価を三角不等式で合わせると $\|f^j\|_2=O(F^{j/2})$ となり、第一式も従う。

特に $\mu_j=\int_{\mathbb T}|X|^{2j}=O(1)$ である。(15) によれば $f^j/F^{j/2}$ と $j!U_j/F^{j/2}$ の $L^2$ 距離は $O(F^{-1/2})$。両者のノルムが有界なので、その二乗の差も同じ程度であり、
$$
 \mu_j=\frac{(j!)^2}{F^j}\sum_n u_j(n)^2r^{2n}+O(F^{-1/2}).
 \tag{2}
$$
これは $u_h$ の末尾上界だけから得た二乗平均の評価である。

## 3　Abel 平均と原点を囲む短い弧

$a=h!$、$p_n=(1-r^2)r^{2n}$ とし、確率重み $p_n$ による平均を $\mathbb E_p$、$m=\mathbb E_p u_h$ と書く。自然密度零の集合の累積個数を $N(t)$ とすると、その $p_n$ 質量は $q=r^2$ に対し $(1-q)^2\sum_{t\ge0}N(t)q^t=o(1)$ である。実際、任意の $\varepsilon>0$ に対し、有限な初項を除けば $N(t)\le\varepsilon(t+1)$ であり、$(1-q)^2\sum(t+1)q^t=1$ である。(1) の上で $(u_h-1)(u_h-g)\le0$ であり、例外上でも $u_h\le H$ だから、
$$
 1-o(1)\le m\le g+o(1),\qquad
 \mathbb E_p u_h^2\le(g+1)m-g+o(1).
 \tag{3}
$$

$M=(1-r^2)F^h$ と置く。正の実点で二位置の一致を数えると
$$
 0\le F^h-aU_h(r^2)\le\binom h2 f(r^4)F^{h-2}=O(F^{h-1}).
$$
従って $am=M(1+O(F^{-1}))$ であり、(3) から $M=am+o(1)$ は有界で正の下界をもつ。(2) の $j=h$ の場合を書き換えると
$$
 \mathbb E_p u_h^2=\frac{M}{a^2}\mu_h+o(1).
 \tag{4}
$$

$-\pi\le\theta\le\pi$ として $I_r=\{|\theta|\le\sqrt{1-r}\}$ と置く。核 $K_r(\theta)=\sqrt{1-r^2}/(1-re^{i\theta})$ の幾何級数を展開し、Fourier 係数の直交性を使うと
$$
 \|K_r\|_2=1,\qquad
 \int_{\mathbb T}X^h\overline{K_r}
 =\frac{\sqrt{1-r^2}}{F^{h/2}} f(r^2)^h=\sqrt M .
$$
分母の絶対値二乗は $(1-r)^2+4r\sin^2(\theta/2)$ である。$r\ge1/2$ では $|K_r|^2\ll(1-r)/\theta^2$ なので、その弧外積分は $O(\sqrt{1-r})$。$\mu_h=O(1)$ と Cauchy–Schwarz の不等式により弧外の内積は $o(1)$、弧内の内積の絶対値は $(\int_{I_r}|X|^{2h})^{1/2}$ 以下である。従って
$$
 \int_{I_r}|X|^{2h}\ge M-o(1),\qquad
 \int_{I_r}|X|^{2j}=o(1)\quad(0\le j<h).
 \tag{5}
$$
後者は Hölder の不等式による上界 $|I_r|^{1-j/h}\mu_h^{j/h}$ から従う。ここで $|I_r|$ は弧の確率測度である。

以下では $b_j=\int_{\mathbb T\setminus I_r}|X|^{2j}$ と置く。二つの証明に共通する帰着を先に述べる。ある定数 $c$ に対して $b_h\ge ac-o(1)$ を示せば、(5) より $\mu_h\ge M+ac-o(1)$。これを (4) に代入し、$M=am+o(1)$ と (3) を使うと
$$
 m^2+cm-o(1)\le\mathbb E_p u_h^2\le(g+1)m-g+o(1).
$$
$m\ge1-o(1)$ で割ることができ、$c\le g+1-(m+g/m)+o(1)$ となる。各 $r$ で $m+g/m\ge2\sqrt g$ だから、
$$
 c\le(\sqrt g-1)^2.
 \tag{6}
$$
この推論では $m$ の Abel 極限の存在を仮定しない。

## 4　正負の位置への順列の割当て

$1\le k<h$ とし、$\ell=h-k$、$Z=f(re^{i\theta})$、$P=Z^k\overline Z^\ell$ と置く。$P$ の展開で、正の $k$ 位置と負の $\ell$ 位置に共通する値がある項の和を $E$、残りの和を $T=P-E$ とする。

まず $F^{-h}\int_{I_r}|E|^2=o(1)$ を示す。正負の位置を結ぶ $k\ell$ 個の一致条件で包除展開する。選んだ等式の辺の連結成分のうち、大きさ $s\ge2$ の成分は、位置の符号の和を $d$ として $\sum_{v\in D}r^{sv}e^{idv\theta}$ を与える。その絶対値は $f(r^s)\le F$ である。非自明な成分が $t$ 個、孤立位置が $j$ 個なら $2t+j\le h$。少なくとも一辺を選んだので $j\le h-2$ である。従って各項の絶対値を $F^{h/2}$ で割ると $F^{t+j/2-h/2}|X|^j\le |X|^j$（$F\ge1$）となる。(5) を有限個の項に適用すれば目的の評価を得る。

$\Delta=|P|^2-|T|^2=2\operatorname{Re}(P\overline E)-|E|^2$ と置く。$F^{-h}\int|P|^2=\mu_h=O(1)$ と直前の評価から、Cauchy–Schwarz により
$$
 F^{-h}\left|\int_{I_r}\Delta\right|=o(1).
 \tag{7}
$$

全周では、$P\overline P$ の展開のうち、正位置の総和と負位置の総和が等しい配置だけが積分に残る。各配置の重みは正である。$T\overline T$ はこのうち両因子の内部で正負に共通元のない配置をちょうど引き去る。従って $\int_{\mathbb T}\Delta$ は、少なくとも片方の因子の内部に一致がある等和配置の重みの総和である。ここで使う非負性は全周積分に関するもので、$\Delta(\theta)$ 自身は負にもなり得る。

全体の正の $h$ 位置に、相異なる値 $v_1,\ldots,v_h$ を**順序を固定して**入れる。負の $h$ 位置にその順列を入れる $h!$ 通りはすべて等和であり、重みは $r^{2\sum_i v_i}$ である。このうち引き去られるものでは、第1因子の正の $k$ 個が第2因子の負の $k$ 位置に入り、第2因子の正の $\ell$ 個が第1因子の負の $\ell$ 位置に入る。逆にこの条件で両因子とも内部の一致を避ける。従って引き去られる順列はちょうど $k!\ell!$ 個であり、残る $h!-k!\ell!$ 個は、両因子に一致がある場合も各一回数えられる。

正位置の順序つき組を動かすと、相異なる組の重みの総和は $aU_h(r^2)=F^h-O(F^{h-1})$ である。これで正位置の順序はすでにすべて数えている。以上の配置に限っても
$$
 F^{-h}\int_{\mathbb T}\Delta\ge h!-k!\ell!-O(F^{-1}).
$$
弧外で $|P|^2=|T|^2+\Delta\ge\Delta$ を使い、(7) を引けば
$$
 b_h\ge F^{-h}\left(\int_{\mathbb T}\Delta-\int_{I_r}\Delta\right)
 \ge h!-k!\ell!-o(1).
$$
(6) に $c=(h!-k!\ell!)/h!$ を入れて
$$
 (\sqrt g-1)^2\ \ge\ 1-\frac{1}{\binom hk}
$$
を得る。中央分割 $k=\lfloor h/2\rfloor$ では $\binom hk\ge h\ge3$。一方、$g=3$ なら左辺は $4-2\sqrt3<2/3$（$25<27$）で、右辺は $2/3$ 以上である。従って $u_{h,D}(n)\le3$ は末尾で成立せず、$u_{h,D}(n)\ge4$ が無限回成り立つ。各部分集合の $h!$ 個の順序は異なる部分集合の順序と重ならないから、その各 $n$ で $r_{h,A}(n)\ge h!u_{h,D}(n)\ge4h!$。これで定理を得た。

## 5　隣接する三次数による別証明

第1–3節の準備を用い、弧外の下界を次数 $h-2,h-1,h$ の間の不等式から求める。$E_j=\sum_n u_j(n)^2r^{2n}$ と置く。これは和が同じ $n$ である $j$ 元集合の**順序つき対** $(U,V)$ を重み $r^{2n}$ で数えたもので、$U=V$ の対も含む。

各対の双方に $b\in D\setminus(U\cup V)$ を加えると、和 $n+b$ の対になる。この操作で掛かる重み $r^{2b}$ の総和は $F-2j$ 以上である。逆に、できた対から取り除ける $b$ は両集合の共通元で高々 $j+1$ 個あり、$b$ を決めれば元の対は一意である。従って
$$
 (j+1)E_{j+1}\ge(F-2j)E_j\qquad(1\le j<h).
$$
(2) より $\mu_j=(j!)^2E_j/F^j+o(1)$ であるから、この不等式の階乗と $F$ のべきを換算すると
$$
 \mu_{j+1}\ge (j+1)(1-2j/F)\mu_j-o(1)
 \ge (j+1)\mu_j-o(1).
$$
最後に $\mu_j=O(1)$ を用いた。$\mu_1=1$ から帰納して $\mu_j\ge j!-o(1)$。また $j<h$ では (5) より $b_j=\mu_j-o(1)$ である。従って $b_{h-2}$ は正の定数以上に保たれ（$h=3$ では $b_1=1-o(1)$）、$b_{h-1}/b_{h-2}\ge h-1-o(1)$ である。弧外で $|X|^h$ と $|X|^{h-2}$ に Cauchy–Schwarz を使うと
$$
 b_h\ge\frac{b_{h-1}^2}{b_{h-2}}
 \ge (h-1)(h-1)!-o(1).
$$
従って (6) には $c=(h-1)(h-1)!/h!=(h-1)/h$ を使える。これはすべての $h\ge3$ で $2/3$ 以上なので、やはり $g=3$ は矛盾する。これにより同じ有限集合 $B$ を避ける四表現の結論が従う。

## 整数検算の記録

中央分割について、正位置を固定し、負位置への全順列を列挙する計算を再実行した。各行の「内部一致あり」が第4節の $h!-k!\ell!$ と一致した。

| $h$ | $k$ | $\ell$ | 全順列 $h!$ | 内部一致なし | 内部一致あり | $4h!$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 2 | 6 | 2 | 4 | 24 |
| 4 | 2 | 2 | 24 | 4 | 20 | 96 |
| 5 | 2 | 3 | 120 | 12 | 108 | 480 |
| 6 | 3 | 3 | 720 | 36 | 684 | 2,880 |
| 7 | 3 | 4 | 5,040 | 144 | 4,896 | 20,160 |
| 8 | 4 | 4 | 40,320 | 576 | 39,744 | 161,280 |

同じスクリプトは $S=\{0,1,3,4,7,9,10,13,17\}$、整数重み $w_v=2^{17-v}$ で、$Z=\sum_{v\in S}w_v e^{iv\theta}$ から $P,T$ の Fourier 係数を別々に計算する。全6行で係数二乗和の差が $(h!-k!\ell!)h!\sum_{V\subseteq S,\ |V|=h}\prod_{v\in V}w_v^2$ 以上となった。また、正側の $k$ 元部分集合にも重みを付けた既存の整数検算を再実行し、$3\le h\le8$、$1\le k<h$ の全27分割で全周二乗和の差が対応する対角下界以上となることを確認した。
