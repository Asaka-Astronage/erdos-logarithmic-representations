# 複数の切断に共通する短差の上限

[検証・出典・再現手順](README.md)

紙の証明。査読の対象と仮定は [検証状況](README.md) を参照。$B\subset[0,N]\cap\mathbb Z$ は整数 Sidon、$s_B(Y)=|(B+B)\cap[1,Y]|/Y$。列に沿って $B$ を変えてよい。$B(Y)=|B\cap[0,Y]|$ と書く。

## 1　単一尺度と複数尺度

$r$ を固定し $H_1,\ldots,H_r=N$ は増大する整数尺度とする。
$$
 \sqrt N=o(H_1),\qquad H_i=o(H_{i+1})\ (i<r)
 \quad\Longrightarrow\quad
 \limsup_{N\to\infty}\sum_{i=1}^{r}s_B(H_i)\le 1/\pi. \tag{3}
$$
特に $H_1, H_2, N$ 全てで $s_B\ge31/240-o(1)$ は不可能。二つの該当尺度の小さい方に $B(H_1)\ge(\beta-o(1))\sqrt{H_1}$ があるだけでも
$$
 \limsup s_B(N)\le(1-\beta^2)/\pi \qquad (\sqrt N\ll H_1\ll N\text{ の双方の比が発散}). \tag{4}
$$

**共通の平滑化。** $L$ を $\sqrt N=o(L)$, $L=o(H_1)$ と選ぶ。整数 $a$ の点質量を $[a,a+L)$ 上に一様に拡げる。部分集合 $E\subseteq B$ の（非正規化）密度を $g_E(t)=L^{-1}\sum_{a\in E}\mathbf1_{[a,a+L)}(t)$ とすると
$$
 \int g_B^2=\frac{|B|}{L}
   +\frac{2}{L}\sum_{d=1}^{L-1}(1-d/L)\nu_B(d)
 \le 1+\frac{|B|-1}{L}. \tag{5}
$$
$\nu_B(d)\le1$ は整数差の一意性。$|B|=O(\sqrt N)$ は差の総数から従う。各尺度に
$E_1=B\cap[0,H_1]$, $E_i=B\cap(H_{i-1},H_i]$ を割り当てる。$\sum_i\int g_{E_i}^2\le\int g_B^2$ は非負性から直接従う。ここでは異なる尺度の和集合が交わらないことを仮定していない。

$f_{i,N}(u)=\sqrt{H_i}\,g_{E_i}(H_i u)$ の二乗積分は $\int g_{E_i}^2$ に等しい。部分列を選び全 $i$ で弱 $L^2$ 極限 $f_i$ を取り、各 $f_i$ は $[0,1]$ に台を持つ。弱下半連続性により
$$
                  \sum_i\|f_i\|_2^2\le1. \tag{6}
$$
一様に拡げた幅は $L/H_i=o(1)$、それより前の点の質量は $O(\sqrt{H_{i-1}/H_i})=o(1)$ なので、$B\cap[0,H_i]$ の全点を $1/\sqrt{H_i}$ 倍した点測度も $f_i(u)du$ に弱収束。対角は $O(1/\sqrt{H_i})$、和0を含める差は $O(1/H_i)$ であり、積測度は境界 $u+v=1$ に質量を持たない。従って $s_B(H_i)\to Q(f_i)=\langle f_i,Tf_i\rangle/2$、$Tf(u)=\int_0^{1-u}f(v)dv$。このコンパクト自己共役作用素の最大固有値は $2/\pi$。実際 $Tf=\lambda f$ を微分すれば $f'(0)=f(1)=0$, $\lambda^2 f''=-f$ となり、各 $\cos((k+1/2)\pi u)$ の固有値は $(-1)^k/((k+1/2)\pi)$ である。よって $Q(f_i)\le\|f_i\|_2^2/\pi$、(6) を用いて (3)。最初から合計の上極限を実現する列を選べる。(4) は $\|f_1\|_2^2\ge(\int f_1)^2\ge\beta^2$ による。[第4回の単尺度版](https://github.com/Asaka-Astronage/sidon-sumset-density/blob/main/PROOF.md)・[既報の尺度積分](../../missing-sums/FULL_REPORT.md)

**平方根境界での定数。** $1\ll H=o(N)$ とし、部分列上で
$$
 B(N)/\sqrt N\to m,\quad B(H)/\sqrt H\to\beta,\quad
 \sqrt N/H\to a\in[0,\infty)
$$
とする。大尺度の弱極限 $f$ について
$$
       \|f\|_2^2\le 1-(\beta-\sqrt{ma})_+^2. \tag{7}
$$
任意の固定 $t>0$ に対し (5) に $L=\lfloor tH\rfloor$ を用いる。旧点による密度の台の幅は $H+L$ 以下、総質量は $B(H)$ なのでその二乗積分は $B(H)^2/(H+L)$ 以上。旧点を除いた残りだけで大尺度の同じ弱極限を与える。上限は従って $1+ma/t-\beta^2/(1+t)$。$t>0$ にわたる下限を取ると (7)。これは $a=0$ の (4) を含む。$H=o(\sqrt N)$ のとき、共通の短差範囲を取りつつ (5) の対角誤差を消すことはできない。

例えば $s_B(N),s_B(H)\to1/\pi$、$H=o(N)$ が成り立つなら
$$
                    \liminf N/H^2\ge 8/\pi^2 .               \tag{8}
$$
単一尺度で等号に近づけば、弱極限は単位ノルムの最大非負固有関数 $\phi=\sqrt2\cos(\pi u/2)$ に一意に決まる。従って $m=\beta=\int\phi=2\sqrt2/\pi$。$N/H^2$ に有限な部分列極限があれば (7) から $ma\ge\beta^2$ となり (8) を得る。これは良い尺度の存在を仮定する帰結である。

## 2　端点に近づく列と Erdős #329

$\kappa=\sup_A\limsup A(x)/\sqrt x$、上限は無限 Sidon 列について取る。$\rho=\max_{0<t\le1}t^{-1/2}\int_0^t\phi(u)du$ とし、$x_0\in(0,\pi/2)$ を $\tan x_0=2x_0$ の唯一の正根とすれば
$$
 t_*=2x_0/\pi,\qquad \rho=2\sin x_0/\sqrt{\pi x_0}=0.96052268\ldots .
$$
もし $\kappa<\rho$ なら
$$
 \delta_{\rm up}(2)\le\frac1\pi-\frac{4}{5\pi}
   \big(\rho\sqrt{1-\kappa^2}-\kappa\sqrt{1-\rho^2}\big)^2. \tag{9}
$$
各無限 $A$ の上密度を実現する弱極限 $f$ は $\|f\|_2\le1$。単位ベクトル $v=\mathbf1_{[0,t_*]}/\sqrt{t_*}$ とすると $\langle f,v\rangle\le\kappa$, $\langle\phi,v\rangle=\rho$。直交補空間で Cauchy–Schwarz を使うと、$\langle f,\phi\rangle\le\kappa\rho+\sqrt{(1-\kappa^2)(1-\rho^2)}$（右辺は第1変数が $\rho$ 以下の間は増加）。$\phi^\perp$ 上の最大固有値は $2/(5\pi)$。これで (9) が全 $A$ に共通し、最後に上限を取れる。特に $\delta_{\rm up}(2)=1/\pi$ なら $\kappa\ge\rho$。$\kappa<\rho$ の証明は得ていない。[#329 の定式化](https://www.erdosproblems.com/329)

逆方向の比較も数値予想を評価する際に要る。常に $\delta_{\rm up}(2)\ge\kappa^2/4$。$[0,N]$ の全非順序対が $2N$ までに異なる和を作るからである。また **$\kappa=1$ なら $\delta_{\rm up}(2)\ge1-1/\sqrt2$**。各 $\epsilon$ で $\limsup A(N)/\sqrt N>1-\epsilon$ の無限列を選び、その上極限を与える無限個の切断を使う。部分列の極限 $f$ は $\|f-1\|_2^2\le2\epsilon$。従って積密度の $L^1$ 距離は $\|f\otimes f-1\|_1\le2\sqrt{2\epsilon}$。$[0,N]$ の対だけを $\lfloor\sqrt2 N\rfloor$ まで数えると、[ANCHORS §2](ANCHORS.md) の三角形の面積より上密度は $1-1/\sqrt2-O(\sqrt\epsilon)$ 以上。上限を取り $\epsilon\to0$ とする。単一の $A$ で $\kappa$ が達成される仮定は不要である。例えば $\delta_{\rm up}(2)\le0.130$ の証明は $\kappa\le\sqrt{0.52}=0.721110\ldots$ をも含む。

**動く周波数。** 任意の整数 Sidon 切断列で上記の弱極限 $f$ があり、$N\|\theta_N\|\to\infty$ なら
$$
 \|f\|_2^2+\limsup\frac1N\left|\sum_{a\in B}e(a\theta_N)\right|^2\le1. \tag{10}
$$
証明では平滑化のシフトを $D=\{1\le h\le L:\|h\theta_N\|\le 1/K\}$ に絞る。例えば $L=\lfloor N^{3/4}\rfloor,K=\lfloor N^{1/16}\rfloor$。$0,\theta_N,\ldots,L\theta_N$ を円周の $K$ 箱に分け、同箱内の点対の差を数えれば $|D|\gg L/K\gg\sqrt N$（一つの差は高々 $L$ 対）。$w(n)=\sqrt N\,|D|^{-1}\sum_{h\in D}\mathbf1_B(n-h)$ とする。異なるシフト対の非零差はそれぞれ $B$ 内で高々一度なので
$$
 N^{-1}\sum_n w(n)^2\le 1+(|B|-1)/|D|.
$$
各 $[n/N,(n+1)/N)$ に $w(n)$ を延ばすと弱極限は $f$。同区間で一定値 $e(-n\theta_N)$ を取り $0\le n\le N+L$ だけに台を持つ関数 $v_N$ はノルム $1+o(1)$ で弱収束先は零（区間の等比級数を $N$ で割り、階段関数の稠密性を使う）。$\langle w,v_N\rangle$ は $P_B(\theta_N)/\sqrt N$ に $|D|^{-1}\sum_{h\in D}e(h\theta_N)=1+o(1)$ を掛けたもの。$w-f$ のノルムの上限と Cauchy–Schwarz が (10) を与える。従って $s_B(N)\to1/\pi$ なら全てのこうした周波数で $P_B(\theta_N)=o(\sqrt N)$。近似の対象は余弦密度である。点数を最大にした場合の Fourier 一様性と、Bohr 集合での平滑化には先行がある。[Ortega–Prendiville, Theorem 1.2](https://arxiv.org/pdf/2110.13447)・[Prendiville §2](https://arxiv.org/pdf/2005.03484)

## 3　切断の剰余が一枚の巡回 Sidon 表にほぼ収まる場合

**定理3.** $N\to\infty$、$m=m_N\to\infty$, $m=o(N^2)$。法 $m$ の巡回 Sidon 集合 $D$ が、使わない非零の有向差を $O(\sqrt m)$ 個しか持たないとする。$B\subseteq[0,N]$ は整数 Sidon で、$B$ のうち $D$ の剰余を持たない点は $o(\sqrt N)$ 個とする。このとき
$$
             \limsup s_B(N)\le 1-1/\sqrt2=0.292893\ldots<1/\pi.       \tag{11}
$$
$D,m$ は $N$ ごとに選べ、同じ剰余を複数の高さに置いてもよい。上密度を実現する列に仮定があればその無限集合の上密度にも (11) が成立する。有限表に対しては定数は鋭い。

**証明.** $d=|D|$, $J=m-1-d(d-1)$ とする。$J=O(\sqrt m)$ より $d\sim\sqrt m$。非自明指標の和 $P(k)=\sum_{x\in D} e(kx/m)$ について $|P(k)|^2=d-1-\sum_{t\text{ 未使用}}e(kt/m)$ なので $|P(k)|\le\sqrt{d+J}$。従って $D$ の最小代表を $m$ で割り各点に $1/\sqrt m$ を置いた測度は $[0,1]$ 上の一様測度に弱収束（円周上の Fourier 係数を使い、切れ目は極限零測度）。例外点を含む和は $o(N)$ 個、以下これを除く。

$m/N\to0$ なら各剰余に $k_x$ 個の点があり、$K=\sum k_x$ とすると $\sum_x\binom{k_x}{2}\le N/m$。同じ剰余内の正差は $m$ の倍数で重複できないためである。従って $K^2/d\le K+2N/m$, $K\le d+\sqrt{2dN/m}=o(\sqrt N)$。

$m/N\to\infty$ では、円周上の $I=[0,2N]\cap\mathbb Z$ と重み $w=\mathbf1_I*\mathbf1_{-I}/|I|$ を用いる。大きい $N$ では $m>4N+1$ で、$w\ge1/2$ が $[0,N]$ 上で成立。非正規化 Fourier 変換なら $\widehat w\ge0$、$m^{-1}\sum_k\widehat w(k)=w(0)=1$。ゆえに
$$
 K\le2\sum_{x\in D}w(x)\le 2d(2N+1)/m+2\sqrt{d+J}=o(\sqrt N).
$$
最後に $m=o(N^2)$ を用いた。

残る部分列では $N/m\to t\in(0,\infty)$。重複して持ち上げた点を一剰余一点に戻す削除費用は $\sum(k_x-1)_+\le N/m=O(1)$。残った各点をその最小代表に下げ、さらに $D$ 全体を使うと、$N$ 以下に入る非順序対数は増加するか等しい。最小代表の整数和も Sidon で、被覆数と対数の差は和0の高々1。積測度の極限から元の被覆率の上限は $V(t)/(2t)$、$V$ は [ANCHORS §2](ANCHORS.md) の面積。最大は $t=\sqrt2$ で (11)。$m=p(p-1)$ の Ruzsa 表は $d=p-1$, $J=2p-3$ でこの仮定を満たし、最小代表全部と $N=\lfloor\sqrt2m\rfloor$ で等号に漸近する。ここで得る鋭さは別々の有限表でのもの。Erdős–Freud の有限下界にもこの数値が現れる。[第4回の巡回表の式](https://github.com/Asaka-Astronage/sidon-sumset-density/blob/main/PROOF.md)・[Erdős–Freud の書誌](https://doi.org/10.1016/0022-314X(91)90083-N)
