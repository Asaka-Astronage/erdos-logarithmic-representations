> 定理1・2は ChatGPT 査読成立。初稿の証明提示に穴があり、後退量のべき増大は巡回群でも起きる。

# 三つの壁で実際に数えられるもの

整数上では $M_j(X)=(X+1)^{-1}\sum_{0\le n\le X}r(n)^j$、$P(X)=\max_{n\le X}r(n)$、$T(X)=\lvert A\cap[0,X]\rvert$。群では一周全体の平均、最大、点数を用いる。全て順序付き。

| 例 | $T$ | $M_1$ | $M_2$ | $P$ | 端に置いた一方向の量 |
|---|---:|---:|---:|---:|---|
| 有限巡回群、下の放物線の持ち上げ、$m=p^2$ | $\asymp p$ | $T^2/m\in[1,128]$ | $1\le M_2\le128M_1$ | $\le128$、$p$ に一様 | どの点を起点にしても前方 $h$ 点幅に $O(1+h/p)$ 個。下の $U=O(1)$ |
| Ruzsa の非負整数基底 | $\asymp\sqrt X$ | $\asymp 1$ | $\asymp 1$ | 原著の二乗平均の定理だけでは判定できない | 原点で $U\asymp\log X$ |
| その基底に下記の疎な区間を追加した明示的変形 | $\asymp\sqrt X$ | $\asymp 1$ | $\asymp 1$ | 発散、$P(2\cdot 2^{j^2}+j)\ge j+1$ | 原点で $U\asymp\log X$ |
| Erdős の独立選択、十分大きな定数 $c$、確率1 | $\asymp\sqrt{X\log X}$ | $\asymp\log X$ | $\asymp(\log X)^2$ | $\asymp\log X$ | 原点で $U\asymp(\log X)^{3/2}$ |

## 巡回群

Tang–Chen の定理は全ての十分大きい法に順序付き上限768を与える。実験ではその補題2の $B=Q_3\cup Q_4\cup Q_6\subset\mathbb F_p^2, Q_k=\{(u,ku^2)\}$ を使い、簡単な法 $p^2$ への持ち上げを行う。$p>5, (2/p)=-1$。補題は $1\le r_B\le16$。各座標を $0,\ldots,p-1$ で持ち上げ、$L=\{u+pv:(u,v)\in B\}$、$C=L+\{0,-p\}\pmod {p^2}$ とする。目標の二桁を表す群の点対は、下位桁の繰り上がりによって目標または目標 $+p$ を与える。後者は片方を $p$ 戻せばよい。逆に $r_L$ は上位桁二通りから高々32、二点の平行移動を選んで $r_C\le 4\cdot32$。固定上位桁では二次方程式の根が各曲線で高々2個、二つの平行移動で高々12個。円弧の長さ $h$ で高々 $12(2+h/p)$ 個となる。[Tang–Chen、補題2と主定理](https://www.impan.pl/shop/publication/transaction/download/product/87680)

一方向の量を $U(t,H)=\sum_{1\le d\le H}1_A(t+d)/\sqrt d$ とする。円周では $H<m$ とし添字を円周上に取る。上の区間上界を部分和分すると $U\ll1+\sqrt H/p=O(1)$。整数で $T(h)\asymp\sqrt h$ なら
$U(0,H)=T(H)/\sqrt H+\tfrac12\int_1^H T(x)x^{-3/2}dx+O(1)\asymp\log H$。
全点の巡回差や全加法エネルギーだけを測ると、左端の違いが落ちる。Nathanson の両側整数の一意表示（無順序）は順序付きで1または2。Nešetřil–Serra の総説 §5 では正の方向の直積半群に ET 性を持つ例もある。「近い半群は全て反例」とは読めない。[Nathanson](https://arxiv.org/abs/math/0202137)・[Nešetřil–Serra](https://iti.mff.cuni.cz/series/2008/409.pdf)

## 二乗平均

Ruzsa の原著で直接確かめたのは著者抄録の全被覆と二乗和 $O(X)$。$T(X)^2\le\sum_{n\le2X}r(n)\ll X$ は Cauchy–Schwarz、逆は被覆から $T(X)^2\ge X-O(1)$。下限1と同じ Cauchy–Schwarz で表の平均も従う。有限切断 $S=A\cap[0,X]$ のエネルギーは $|S|^2\le E(S)=\sum r_S^2\ll X$。上と同じ $U$ の計算が適用される。$M_2\le C$ が与えるピークの尾は $\#\{n\le X:r(n)\ge t\}\le C(X+1)/t^2$ までである。[Ruzsa, A just basis](https://link.springer.com/article/10.1007/BF01302934)

表の変形の検算。$S=\bigcup_{j\ge1}(2^{j^2}+[0,j])$ は $S(X)=O(\log(2X))$ 個の点しか持たず、有限切断の差の二乗和は $S(X)^3\ll X$。混合和の二乗和は差の内積 $\sum_d d_A(d)d_S(d)\le\sqrt{E(A_X)E(S_X)}\ll X$。和集合の表現数は両自己和と二つの混合和の和以下なので二乗和はなお $O(X)$。一方、各追加区間の両端の和は区間内だけで $j+1$ 表現を持つ。これでピークと平均を同じ実例で切り離せる。

## 独立選択

1954年原著の明示した上界は $0<f(n)<C\log n$。1956年の本人の論文 §§1–2、pp.129–131 の独立モデルと式 (6)に上下の対数界がある。確率を $p_j=\min(1,c\sqrt{\log(j+2)/(j+1)})$ としても同じ計算になる。固定和 $n$ の非対角・無順序対は互いに素で独立。その期待値は $\sum_{j<n/2}p_jp_{n-j}\sim (\pi c^2/2)\log n$（両端を切って Riemann 和、端は $O(\sqrt\epsilon\log n)$）。$c$ を大きくすれば Chernoff の両側の定数倍偏差確率は総和可能。順序付きはその2倍に対角を足す。 $T(X)$ の期待値は $\sim2c\sqrt{X\log X}$、同じ集中評価を使える。表の各平均の下限は後半区間で得る。ここから一般の乱択法や全ての構成の不可能性は出ない。[Erdős 1954](https://www.renyi.hu/~p_erdos/1954-04.pdf)・[Erdős 1956](https://www.renyi.hu/~p_erdos/1956-17.pdf)

## 既知値と調査範囲

Borwein–Choi–Chu 定理1.1は全係数正の平方級数に対する **sup** の下界8。表1の最大次数264、328（上限6、7）は被覆端とは別である。余有限版の limsup は Konstantoulas が6以上、Li–Zhang は穴の上密度 $<7/32$ でも6以上、8には条件が付く。[BCC](https://www.sfu.ca/~schoia/paper/erdos.pdf)・[Konstantoulas](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/159/4/82814/lower-bounds-for-a-conjecture-of-erdos-and-turan)・[Li–Zhang](https://arxiv.org/html/2605.30922v1)

11:04–11:13 JST の文献照合。2026-09-30〜11-29を含め arXiv と出版社を検索し、November の Yan の累積表現数、Li–Zhang の密度条件、座標ごとに単調な表示、近い和の加数の移動、表示の選択の全変動、局所差のエネルギーを照合した。Yan の量は累積数の一次式からの誤差。下記報告の二つの和の表示の相対位置は別の変数である。検索結果だけから網羅性は主張しない。[Yan](https://arxiv.org/abs/2611.30890)

順位差の構成で扱う幅は、二集合の**同順位の点**の間の距離である。今回の後退量は、二つの目標和について**表示を選び直した後**の座標変位である。NECESSARY の同差の反復は同じ和の四表示を作る。今回の短距離項は異なる二つの差 $u,v$ を、目標和の差 $h=u+v$ で結ぶ。二集合版 Erdős–Fuchs の分散や累積誤差も表示をまたぐ座標対応を測ってはいない。対数の壁の報告からは接頭辞の目的関数と証人を使用した。主任ノート・PAPER2 §§1,6・NECESSARY §4・二集合の分散・対数の壁

計算の再現には NumPy と SciPy を使う。このディレクトリで python3 measure.py を実行して整数列等から profiles.npz を生成し、続けて python3 verify.py を実行する。
