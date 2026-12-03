# 上限8までの二段の差（紙・査読範囲は冒頭の検証情報を参照）

[検証状況・適用範囲・出典](README.md)

**定理2.** $P\subset[0,2m)$、全整数で $r_P\le C\le8$ とする。$U=P\cap[0,m)$、$V=(P\cap[m,2m))-m$、$h=|[m,2m)\setminus(P+P)|$ と書く。整数 $|s|<m$ に対し $e_s=|V\mathbin\triangle ((U+s)\bmod m)|$ とすると
$$
 h+|P|\big(e_s+4\sqrt{2C|s|}\big)
 \ \ge\ \frac{m+s}{4}-\sqrt{5(m+s)}-s_+ .\tag{1}
$$
特に $s=o(m)$ なら、法 $m$ ごとに別の集合と回転を許しても
$$
 \frac h m+2\sqrt C\,\frac{e_s}{\sqrt m}\ \ge\ \frac14-o(1).
$$
成功した倍幅窓は $e_s\ge(1/(8\sqrt C)-o(1))\sqrt m$ 個を必要とする。$h=o(m)$ でも同じ。逆に、無限に多くの $m$ で $s=o(m)$、$e_s=o(\sqrt m)$ となる一つの無限集合 $A$ では、$P=A\cap[0,2m)$ とすると $\underline d(A+A)\le7/8$。この条件つきの系は $C=8$ も含む。

**二つの持上げで何を数えるか。** $B\subset[0,d)$ とし $B\cup(B+d)\subseteq P$ とする。$0\le u<d$ に対し $b_0=r_B(u),b_1=r_B(u+d)$ は通常の整数の表示数。この二枚だけからでも $u+d$ には $2b_0+b_1$、$u+2d$ には $b_0+2b_1$ がある。足すと $3\sigma_B(u)\le2C$。従って $\sigma_B\le\lfloor2C/3\rfloor\le5$ である。Sándor–Yang 定理1(a)をこの巡回集合に適用すると、$B+B$ が法 $d$ で外す剰余は $d/4-\sqrt{5d}$ 個以上ある。[原著の定理1(a)](https://arxiv.org/pdf/1705.03316#page=2)

$d=m+s$ とする。$I=\{a\in U:(a+s)\bmod m\in V\}$ から、$a+s\notin[0,m)$ または $a\ge d$ となる点を除き $B$ とする。これで $B\subset[0,d)$ かつ $B+d\subset P$ の上段である。二つの削除範囲はそれぞれ長さ $|s|$ 以下。長さ $l\ge1$ の整数区間にある $P$ の点の順序対は高々 $2l-1$ 個の整数和に入るので、その点数は $\sqrt{C(2l-1)}$ 以下である。$s=0$ なら削除は零。$P_0=B\cup(B+d)$ とおくと
$$
 |P\setminus P_0|=|U|+|V|-2|B|=e_s+2|I\setminus B|\le e_s+4\sqrt{2C|s|}.
$$
長さ $m$ の標的窓は法 $d$ の相異なる剰余を $\min(m,d)$ 個含む。先の未被覆剰余のうち少なくとも $d/4-\sqrt{5d}-(d-m)_+$ 個がこの窓にも現れる。どれも $P_0+P_0$ に入らず、外した点を戻して増える和は高々 $|P\setminus P_0|\,|P|$ 個。これで (1)。$|P|^2\le C(4m-1)$ を代入すれば漸近式が出る。下密度の系では接頭辞 $[1,2m-1]$ に少なくとも $(1/4-o(1))m$ 個の穴がある。□

完全に同じ二枚なら $m\ge36$ で全被覆は既に不可能である。実際、全剰余が埋まれば $R_m\le5$ となり既知の分類に矛盾する。(1) は少し異なる二枚、回転、旧点も窓の穴数に換算する。例えば旧点を $o(\sqrt m)$ 個追加した程度では線形個の穴を埋めきれない。遠く離れた孤立した成功尺度を許すため、連続する多数の二進段のコピーを仮定する既報の定理と前提が異なる。[Sándor–Yang, Corollary 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/92355#page=2)・[既報の連続段の定理](../../separated-bases/ROTATION_BOUND.md)
