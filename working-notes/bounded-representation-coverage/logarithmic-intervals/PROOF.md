# 上限7での有限接頭辞の欠損

[検証状況・適用範囲・出典](README.md)

整数は非負、表現は順序付きで対角を含む。$R(n)=r_A(n)$、$E=\{n\ge0:R(n)=0\}$ とする。以下の解析での仮定は全ての $n$ で $R(n)\le7$。有限集合も含む。主要な入力は [Hesse 原稿 §§2–5](https://github.com/azxer-gif/erdos-turan-lower-bound-8) の二行証明書である。ここでは対数区間の長さを固定したまま左端を無限大にする。そのため原著の漸近不等式に吸収される端点を追う。

**定理.** $\eta=e^{-40204}/10000$ とする。絶対定数 $X_0$ があり、任意の整数 $X\ge X_0$ と任意の $A\subseteq\mathbb N_0$ について、全域上限が7なら
$$
 |E\cap[1,X]|\ \ge\ \eta X. \tag{1}
$$
$R(n)\le7$ を $0\le n\le X$ のみで仮定しても、十分大きい $X$ に対して (1) の右辺を $\eta\lfloor X/2\rfloor$ とした式が成立する。

## 1　尺度ごとの角積分

$t=e^{-u}$、$x=e^{-2t}$、$\sigma=1-x$、$f(z)=\sum_{a\in A}z^a$ とする。$d=\sigma\sum_{n\in E}x^n$、$\alpha=\sigma f(x)^2$、$\beta=\sigma\sum_n R(n)^2 x^n$ とおく。$0\le\alpha\le7,\ 0\le\beta\le49$。$A(y)^2\le7(2\lfloor y\rfloor+1)$。奇数表示の位置は $2\cdot A$ 上に限られ、そこへの Abel 質量は $O(\sqrt t)$ で一様。$\sigma f(x^2)\le\sigma\sqrt{7/(1-x^2)}$ からも直ちに出る。正の偶数水準 $2,4,6$ では $R^2\le8R-12$ なので
$$
 \beta\le 8\alpha-12+12d+O(\sqrt t). \tag{2}
$$
この段階で各点の上限7を使う。

$Z(w,\theta)=(2t)^{1/4} f(e^{-tw+i\theta})$、$d\mu=d\theta/(2\pi)$。$q=q_t(\theta)$ は原著 (2.2) の偶関数の角度マスクとする。$0\le q\le1$、$0,\pi$ 各中心の半径 $\sqrt t$ で零、半径 $t^{1/4}$ の外で1。$\|t\partial_\theta q\|_\infty=O(\sqrt t/u)$、$\|\partial_u q\|_\infty=O(1/u)$。原著 (2.3)–(2.4) で $\pi$ の非負の射影寄与を捨てれば
$$
 \int q|Z(1)|^4\,d\mu\le\beta-\alpha^2+O(t^{1/4}),\qquad
 \int q|Z(1)|^2\,d\mu=\sqrt\alpha+O(t^{1/8}). \tag{3}
$$
一様性を確認する。$F=f(e^{-t+i\theta}),\,K=(1-e^{-t+i\theta})^{-1}$ とすると、Parseval により $\sigma\|F^2\|_2^2=\beta,\ \sigma\|K\|_2^2=1,\ \sigma\langle F^2,K\rangle=\alpha$。零の小弧の外では $\sigma\int |K|^2=O(\sqrt t)$。小弧上で Cauchy–Schwarz を使えばそこに少なくとも $\alpha^2-O(t^{1/4})$ の正規化四次質量がある。二次質量については二つの除外弧の測度が $O(t^{1/4})$ で、全四次質量が一様有界。全二次質量は $\sqrt{2t/\sigma}\sqrt\alpha$。いずれの誤差にも $A$ 固有の定数を要しない。

## 2　固定長の対数平均と両端

$I=[U,U+L],\ L\ge1$。$L_I$ は $du/L$ による平均、$\mathcal E$ はさらに $q\,d\mu$ を掛けた積分、$m=\mathcal E|Z(1)|^2,\ B=\mathcal E|Z(1)|^4$ とする。以後 $o(1)$ は固定 $L$ で $U\to\infty$ としたとき全ての $A$ に一様な量。$D=-\partial_w$ として
$$
 U_a=(D^aZ)(1),\qquad W_{i,a}=D^a\!\left[(D^iZ)^2\right]\!(1).
$$
次は固定添字についての非加重の角 $L^2$ ノルム二乗の上界である。
$$
 \|U_a\|_2^2\le P_a+o(1),\quad P_a=4(2a)!,\qquad
 \|W_{i,a}\|_2^2\le Q_{i,a}+o(1),\quad
 Q_{i,a}=49\,\frac{(2a+4i)!}{2^{2a+8i}}. \tag{4}
$$
実際 $(tn)^{2a}e^{-tn}\le(2a)!$、$f(e^{-t})^2\le7/(1-e^{-t})$ から前者の係数は $\sqrt{14}+o(1)<4$ で足りる。後者は $n$ 次の係数の絶対値が $\sqrt{2t}e^{-tn}(tn)^{a+2i}R(n)/4^i$ 以下であることによる。二加数の積は $n^2/4$ 以下。二乗して和を取り、$2t\sum_{n\ge0}(tn)^k e^{-2tn}\to k!/2^k$ を使う。$k=0$ では $0^0=1$。

$H_{a,b}$ を $\mathcal E(U_a\overline{U_b})$ または $\mathcal E(W_{i,a}\overline{W_{j,b}})$ とする。対応する $\lambda$ は順に $1/2,\ 1+2i+2j$、ノルム二乗の上界列を順に $(p_a,p'_b)=(P_a,P_b)$ または $(Q_{i,a},Q_{j,b})$ と書く。任意の一歩 $(a,b)\to(a+1,b)$ または $(a,b+1)$ で
$$
 \left|H_{\rm next}-\tfrac{\lambda+a+b}{2}H_{a,b}\right|
 \le \frac{p_a+p'_b}{2L}+o(1). \tag{5}
$$
角の部分積分で二つの次項の差は $o(1)$。$-it\partial_\theta$ が各非共役因子を一つ上げるからで、$\theta$ の境界項はない。$u$ 微分で両次項の和が出る。実際 $\partial_u U_a=U_{a+1}-(a+1/4)U_a$、$\partial_u W_{i,a}=W_{i,a+1}-(2i+a+1/2)W_{i,a}$。マスクの微分の寄与は $O(1/U)$。区間両端の各積分の絶対値は (4) の相加相乗平均で $(p_a+p'_b)/2+o(1)$。両端を引いて $L$ で割り、次の一項を解く際さらに2で割ると (5) になる。原著 (3.1)–(3.4) の移動区間版である。二行だけを使うので (3.6) の尺度シフトは不要である。

## 3　二行の計算

$c_{ij}=\mathcal E(W_{i,0}\overline{W_{j,0}})$、$c_{00}=B$。偶マスクと実係数から全ての $H$ は実数。項 $(a,b)$ の主係数 $f_{a,b}$ と誤差係数 $e_{a,b}$ を (5) で計算する。$(f,e)=(1,0)$ から左添字を $a$ 回、次に右添字を $b$ 回増す。現在の添字を $(v,w)$ として
$$
 (f,e)\longmapsto \left(kf,\ ke+(p_v+p'_w)/2\right),\qquad
 k=(\lambda+v+w)/2. \tag{6}
$$
これで $|H_{a,b}-f_{a,b}H_{0,0}|\le e_{a,b}/L+o(1)$。$m$ と $c_{ij}$ は有限区間での実測値のまま使う。

$Y_i=L_i(D)Z(1)$（作用後 $w=1$ で評価）とし、
$L_0(s)=1,\ L_1(s)=s-1/4,\ L_2(s)=s^2-3s/2+3/16$。
$V=\sum v_{ij}Y_i\overline{Y_j},\ W=\sum w_{ij}Y_i\overline{Y_j}$ の二行は [Hesse §4.1](https://github.com/azxer-gif/erdos-turan-lower-bound-8) と同じである。
$$
 (v_{ij})=\begin{pmatrix}37&12&0\\12&48&32\\0&32&0\end{pmatrix},\qquad
 (w_{ij})=\begin{pmatrix}0&16&0\\-16&0&32\\0&-32&0\end{pmatrix}.
$$
有限の展開で $|\mathcal E V-43m|\le3296/L+o(1)$。$\mathcal E(|V|^2+|W|^2)$ の係数は次の通り。

|基底の項|主係数|誤差の分子（分母 $L$）|
|---|---:|---:|
|$c_{00}$|1701|256711|
|$c_{01}$|0|365687|
|$c_{11}$|0|43512|

表の作り方は以下で再現できる。$Z_{ij}=Y_i\overline{Y_j}$ の積 $Z_{ij}\overline{Z_{kl}}$ に対し、二つの非共役因子の添字は $i,l$、共役因子は $j,k$。それぞれの積多項式を二変数 $s,v$ について対称化し、$S=s+v,\ V'=sv$ で展開する。単項式 $S^a(V')^i$ は $W_{i,a}$ に対応する。共役で交換できる二組 $((i,a),(j,b))$ を辞書順に揃え、同じ項を全て足してから (6) に入れる。誤差は各係数の絶対値に $e_{a,b}$ を掛けて加える。平均 $\mathcal E V$ には $L_i(s)L_j(v)$ の各項をそのまま $U_a\overline{U_b}$ に当てる。[有理数検算](certificate.py)・[出力](certificate.txt)

$\mathcal E1\le1$ なので $\mathcal E|V|^2\ge|\mathcal E V|^2\ge 1849m^2-2\cdot43m\,|\mathcal E V-43m|$。$m\le4+o(1)$ より
$$
 B\ge \kappa m^2-\frac{1799734}{1701L}-o(1),\qquad \kappa=\frac{1849}{1701}. \tag{7}
$$
ここで $1799734=665910+2\cdot43\cdot4\cdot3296$。後の下界で使う余裕はこの絶対誤差を含む。

## 4　穴の個数への変換

$y=\sqrt\alpha$、$h(y)=8y^2-y^4$。$y_*=\sqrt{8/3}$ とし、$[0,y_*]$ では原点と $(y_*,h(y_*))$ を結ぶ直線、それ以上では $h$ と等しい関数を $\phi$ とする。$h(y)/y$ が $y_*$ で最大になり、そこで直線と曲線が接するので、$\phi$ は凹な優関数。$0<\kappa<8/3$ では $\phi(y)-\kappa y^2$ が直線部分で非減少、残りの最大は $y^2=(8-\kappa)/2$ での $(8-\kappa)^2/4$。また (3) で $m=L_I y+o(1)$。スカラー平均 $L_I$ は確率平均であり、(2), (3), Jensen, (7) から
$$
 \begin{split}
 B&\le\phi(m)-12+12L_I d+o(1),\\
 L_I d&\ge d_*-\frac{899867}{10206L}-o(1),
 \qquad d_*=1-\frac{(8-\kappa)^2}{48}
           =\frac{609167}{138883248}. \tag{8}
 \end{split}
$$
$\phi$ はここで使う有界域上で Lipschitz 連続。$m$ の正の下界を仮定していない。

$L=40204=\lceil2(899867/10206)/d_*\rceil$ と固定する。$Y=1/(2t)=e^u/2$ が $Xe^{-L}/8$ から $X/8$ を動くよう $U=\log(X/4)-L$ とする。どの $A$ でも $H_X=|E\cap[0,X]|$ から、全てのこの $Y$ に対して
$$
 d=(1-e^{-1/Y})\sum_{n\in E}e^{-n/Y}
 \le H_X/Y+e^{-(X+1)/Y}\le 8 e^L H_X/X+e^{-8}.
$$
(8) の右辺は $d_*/2-o(1)$ 以上である。$e^{-8}<1/2000$、$d_*/2-1/2000>8/10000$ で厳密な余裕があるため、$H_X$ から和0を除いても、全ての十分大きい $X$ に対して (1) を得る。一様な $o(1)$ により $X_0$ は $A$ に依存しない。$X_0$ の数値は算出していない。接頭辞内の上限しかないときは $A'=A\cap[0,\lfloor X/2\rfloor]$ を使う。$R_{A'}$ は全域で7以下かつ $0\le n\le\lfloor X/2\rfloor$ で元の表現数と一致する。□

**倍幅窓の始点。** 各大きい $X$ で、少なくとも一つの穴 $h\in[\lceil\eta X\rceil,X]$ がある（正の穴を小さい方から数える）。$\lfloor h/2\rfloor+1\le x\le h$ の全始点で $h\in[x,2x)$。したがって $[1,X]$ に長さ $\ge\eta X/2$ の、倍幅窓の全被覆に失敗する始点だけの連続区間がある。

**上限8で止まる箇所。** $R=8$ では (2) の係数不等式に12不足する。有効水準2,8にそれぞれ質量 $2/3,1/3$ を置くと穴零、$\alpha=4,\beta=24$。 (3) の零角除去後の上枠は $24-16=8$、(7) の誤差零での下枠は $4\kappa<8$。この水準分布はスカラー制約の可行例であり、整数集合の構成ではない。同じ二行と同じ水準評価を繰り返しても、上限8一般には届かない。
