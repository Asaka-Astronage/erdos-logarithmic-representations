# 全ての固定劣対数冪で、被覆する整数と良い尺度の対数密度を1にできる（未査読）

**第1回命題10の保証区間の本数を数えると、完全被覆を保てる対数半幅を任意の $o(u^\epsilon\log u)$、$u=\log X$ まで広げられる。定量式は (7)。**

任意の固定 $0<\epsilon<1$ に対し、一つの $A\subset\mathbb N_0$ で次の三条件を同時に満たせる。
\[
 \sup_{n\le X} r_A(n)\ll_\epsilon(\log(2+X))^\epsilon,
 \qquad |A\cap[x,x+\sqrt x]|\ll_\epsilon1,
 \qquad \sum_{\substack{1\le n\le X\\n\notin A+A}}\frac1n=o(\log X).       \tag{1}
\]
さらに $v_\epsilon(u)=u^\epsilon\log u/\log\log u$（十分大きい $u$）とする。任意の固定 $C>0$ に対し、対数密度1の尺度 $X$ では、$[Xe^{-Cv_\epsilon(\log X)},Xe^{Cv_\epsilon(\log X)}]$ の全整数 $n$ が、両加数 $\ge c_\epsilon n$ の表示を持つ。従って同じ尺度で
\[
                         H_A(X)\le X e^{-C v_\epsilon(\log X)}+1.       \tag{2}
\]
特に $H_A(X)/X\to0$ となる尺度の集合を対数密度1にできる。一方、この構成は各群の直前に長い空白を残し、$\limsup H_A(X)/X=1$。固定 $\eta>0$ に対する $O(X^{1-\eta})$ を保証する尺度は得られていない。$\epsilon$ は最初に固定し、(1) の定数も集合もそれに依存する。

## 1　出発点と被覆の意味

$\log X=u$ の実軸での相対長さが、$[0,S]$ で $S\to\infty$ のとき1に収束することを対数密度1と呼ぶ。整数についての (1) の $1/n$ と整合する。$\mathcal B(D,\alpha)$ は、ある $d,d'\in D$、$d,d'\ge\alpha n$ で $n=d+d'$ となる整数全体とする。指数 $\beta$ の仮定を、全点の上限 $O((\log n)^\beta)$、平方根窓 $O(1)$ に加え、ある固定 $\alpha>0$ と任意の固定 $C$ で
\[
 d_{\log}\{Y:[Ye^{-Cv_\beta(\log Y)},Ye^{Cv_\beta(\log Y)}]\cap\mathbb N\subset\mathcal B(D,\alpha)\}=1             \tag{3}
\]
と書く。平方根対数 $\beta=1/2$ から出発でき、$\beta\ge1/2$ の各固定指数にも直接適用できる。[完全被覆帯の構成](LOG_DENSE_BANDS.md) では $w=k\log k$ に比べて $v_\beta=o(w)$、空白 $g=o(w)$。各帯の両端から $Cv_\beta$ の幅を落としても対数密度1である。同構成の帯の表示は平衡である。現行商 $H$ から二順位移動と繰上がりを引いた $y\ge3H/4$ を上位の平衡基底で表示するため、持ち上げ後の両加数も元の整数の一定割合以上になる。

## 2　指数を下げる一回の持ち上げ

(3) がある $0<\beta<1$ で成り立っているとする。任意の
\[
                 \frac{\beta}{1+\beta}<\epsilon<\beta
\]
に対し、(3) の $\beta$ を $\epsilon$ に替えた結論が成り立つ。$\delta=\epsilon/\beta$ と置くと $1-\epsilon<\delta<1$ である。

[前の構成](LOG_DENSE_BANDS.md) と同じく $M_j$ は $2^{192}$ のべき、$u_j=\log M_j$ とし、今回は
\[
              w_j=u_j^\delta,\qquad g_j=u_j^{1-\epsilon},\qquad
              R_j=\lfloor e^{w_j}\rfloor,
              \quad u_{j+1}=u_j+w_j+g_j+O(1)                         \tag{4}
\]
とする。$R_j\le M_j$、$g_j=o(w_j)$、$w_j=o(u_j)$。先に決定した整数の全履歴に対し、[薄い過去の選択補題](LOG_DENSE_BANDS.md) §1 で低位表 $B_j$ を取る。過去の最大点は $\ll M_{j-1}R_{j-1}$、必要な対数の間隔は $\asymp u_j^{1-\epsilon}$ で、現在との全混合ピークは $O(u_j^\epsilon)$。

上位には今回、完全な余有限基底の代わりに (3) の集合 $D$ を使う。低位 $c_l$ の順位移動 $s_{l,i}=[l]_{\lfloor U_i/16\rfloor}$ と商の範囲を [同 §2](LOG_DENSE_BANDS.md) と同じに取り、上位点 $d$ の範囲は $D\cap[\alpha U_i/2,\min(U_i^2,R_j)]$ とする。平方根窓の証明は $D$ の平方根窓だけを使う。自己表示の計数では固定した低位対について、小さい商 $\le\sqrt H$ は相手の窓で定数個、両商 $>\sqrt H$ なら各々の $i$ が定数通りである。実際 $h\asymp_\alpha d$、$U_i\ll h\ll U_i^2$、$\log U_i$ は二倍ずつ増すので $\sqrt H\le h\le H$ に対応する $i$ は定数個。固定 $i$ の順位移動は定数で、残りは $D$ 内の一目標の表現となる。従って群内ピークは $O((\log(2+R_j))^\beta)=O(u_j^\epsilon)$。この二計数には $D$ の被覆率を使っていない。群の支持 $[c_0M_j,C_0M_jR_j]$ は (4) により十分離れており、全点・全窓に結論が移る。

$H=\lfloor n/M_j\rfloor$ が所定の高さにあり、$[3H/4,H]\cap\mathbb N\subset\mathcal B(D,\alpha)$ なら、$n$ は確実に覆われる。実際 $c_l,c_{l'}$ で低位を合わせ、$U_i\le H<U_i^2$ を選ぶ。上位目標 $y=H-e-s_{l,i}-s_{l',i}$ は $3H/4\le y\le H$（$U_0$ は十分大きい）。二つの平衡加数は $\ge3\alpha H/4$ かつ $\le\min(R_j,U_i^2)$ に入り、持ち上げの範囲を満たす。対応する二点は各々 $\ge\alpha n/2$ となる。

## 3　高さの対数密度を各群の対数密度に移す

$0<\tau<1/2$ をまず固定する。第 $j$ 群の $y=\log(X/M_j)$ が $\tau w_j\le y\le(1-\tau)w_j$ を走る区間を取る。ここでは $u=\log X=u_j+y\sim u_j$ で
\[
        v_\epsilon(u)\ll_{\tau,\epsilon,\beta}v_\beta(y),\qquad
        v_\epsilon(u)=o(w_j).                                        \tag{5}
\]
$y\asymp_\tau u_j^{\epsilon/\beta}$ による。従って所定の $C$ に対し十分大きい固定 $C'$ を選べば、$[Xe^{-Cv_\epsilon(u)},Xe^{Cv_\epsilon(u)}]$ の全ての整数に必要な上位目標は $[\exp(y-C'v_\beta(y)),\exp(y+C'v_\beta(y))]$ に含まれる。商の丸めと $3/4$ の比による定数距離も吸収した。群の両端は (5) により越えない。

仮定 (3) から、この広い上位区間全体で平衡表示を確保できない $y\in[\tau w_j,(1-\tau)w_j]$ の長さは $o(w_j)$。必要なのは原点から $w_j\to\infty$ までの密度であり、一様短区間版の仮定を用いていない。よって一周期当たり下位で失う割合は $\le2\tau+o(1)+g_j/w_j$。最後の不完全な一周期は全対数長の $o(1)$、$\tau\downarrow0$ で (3) が指数 $\epsilon$ と平衡定数 $\alpha/2$ について従う。

一回に到達できる条件は $1/\epsilon<1/\beta+1$。$\beta=1/2$ から、逆数を各回1未満ずつ増やせば、どの固定 $\epsilon>0$ にも有限回で到達する。$C$ を変えても構成は同じ。整数 $n$ の漏れを含む単位区間は十分先で (3) の不良尺度に入るため (1)、良い尺度の左側の全被覆から (2)。一番外の $g_j\to\infty$ による空白は各回で残る。なお $u_{j+1}/u_j\to1$ と各空白の長さ $\gg M_j$ から、この具体的な集合は全ての十分大きい尺度で $H_A(X)\ge X^{1-o(1)}$ でもある。対数密度と固定冪の目標の違いはここで実際に生じる。∎

**有限検算。** 意図的に穴を持たせた四帯の上位集合で、$[3H/4,H]$ 全てに平衡表示がある商にだけ保証を出し、低位四模型でそれらの全整数が実際に平衡表示されることを確認した。別に指数 $1/2,0.4,0.3,0.24$ の四回分の対数区間を再帰的に展開し、各周期の境界・交差を検査した。[実装](check_nested_bands.py)・数表

## 4　以前の評価との差と、完全帯の本数

第1回の §8 命題10では、任意の固定 $0<\sigma<\epsilon$ に対し、$\log X\le S$ で平衡被覆を欠く二進尺度は既に $O(S^{1-\sigma})$ 個だった。従って (1) の調和和の密度0自体はそこで達成済みである。そこから二進尺度を一個ずつ拡げた既報の穴評価は、$\gamma<\epsilon$ で $H_A(X)\le X\exp[-(\log X)^\gamma]$。今回加わる情報は、悪い尺度が**いくつの区間にまとまるか**である。第1回 §8

具体的に、同じ一集合について、$S\le u=\log X\le2S$ の中に有限個の互いに素な実区間を取り、各区間上の全整数を平衡に覆う。それらの区間の個数 $N(S)$ と補集合の長さ $E(S)$ は同時に
\[
 N(S)\ll_{\epsilon,\sigma}\frac{S^{1-\epsilon}}{\log S},\qquad
 E(S)\ll_{\epsilon,\sigma}S^{1-\sigma}.                                    \tag{6}
\]
従って任意の $h\ge0$ について
\[
 \big|\{u\in[S,2S]:[e^{u-h},e^{u+h}]\cap\mathbb N
           \not\subset\mathcal B(A,\alpha)\}\big|
 \ll_{\epsilon,\sigma} S^{1-\sigma}+h\frac{S^{1-\epsilon}}{\log S}.         \tag{7}
\]
実際、各完全区間を両端から $h$ ずつ縮めて失う長さは合計 $2hN(S)$ 以下である。$(7)$ から、(2) の指数を任意の $h(u)=o(u^\epsilon\log u)$ に替えられ、正の小定数倍 $h=t u^\epsilon\log u$ でも不良割合の上極限は $O_{\epsilon,\sigma}(t)$ となる。従来の $u^\gamma$ との差はここにある。これは全尺度での固定冪の節約ではない。

**(6) の証明。** 初回の指数を $1/2<\nu<1$ とし、完全帯の幅を $w=u^\nu\log(u^\nu)$ とする。$[S,2S]$ に当たる周期は $O(1+S/w(S))$ 個、一周期の補集合の長さは $O(1+u^{1-\nu})$。従って帯数は $O(S^{1-\nu}/\log S)$、失う長さは $O(S^{1-(2\nu-1)})$。幅 $[0,W]$ での同じ上界も、原点付近の定数誤差を入れた二進和で成立する。

次に指数 $\beta$ の保証区間を使い、第2節の $w=u^\delta,\ \delta=\epsilon/\beta$ の群を作る。上位の $[0,w]$ の保証区間を定数幅だけ両端から削り、$[O(1),w-O(1)]$ に切って平行移動すれば、残りは下位の保証区間である。これは全整数を覆うために必要な上位目標の対数が $\log(n/M)+[-O(1),O(1)]$ に入るためである。各群の区間数は $O(1+w^{1-\beta}/\log w)$。指数 $a_\beta<\beta$ で上位の補集合長が $O(w^{1-a_\beta})$ なら、区間を削る総誤差もこの中に入り、外側の空白まで加えた一群の損失は $O(w^{1-a_\beta}+u^{1-\epsilon})$。$[S,2S]$ に当たる高々 $O(1+S/S^\delta)$ 群全部を足す。不完全な最初・最後の群も丸ごと上から数えてよい。帯数は $O(S^{1-\epsilon}/\log S)$ となり、損失の節約指数は $a_\epsilon=\min(\delta a_\beta,\delta+\epsilon-1)$。第1回と同じく、1から $1/\epsilon$ までの逆指数の刻みを $t<1-\sigma/\epsilon$ にすれば、各段で $a_\epsilon/\epsilon\ge1-t$。初回も $a_\nu=2\nu-1$ で同じ式である。有限回で (6) が従う。∎

**検算。** 四層の実対数区間で、それぞれ全端点から実際に幅 $h$ を削り、不良長を補集合長と $2hN$ の和で上から照合した。この数表は区間計数の検算であり、整数部分の独立検算は第3節末に置いた。[検算コード](check_band_components.py)・数表
