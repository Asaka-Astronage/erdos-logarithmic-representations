# 原典と比較の基準（未査読）

表現数は、本文では対角を含む順序付きの個数とする。非負整数で全被覆を作れば、集合を 1 だけ右へ移して正整数で余有限被覆になる。以下では著者がどの集合、どの和、どの例外を数えたかに着目した。

| 原典と確認箇所 | 確認した主張と今回の設計への意味 |
|---|---|
| Nathanson (2003), Theorems 1, 2 と §2 の帰納法 | 整数全体では順不同の表示をすべての和についてちょうど一つにできる。未被覆の小さい整数に対し、遠くの正負の二点を入れ、旧和から離す。任意に疎な例と、貪欲に選んで対数規模の例を扱う。非負の二数で同じ穴を埋めると両者とも穴の値以下に拘束される。[著者の掲載論文](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2003-102.pdf) |
| Sárközy–Sós (1997), §4, Theorem 4.3, Lemma 4.1, pp.137–138 | 二進の偶数位置集合 $E$、奇数位置集合 $2E$ は一意な混合分解を与える。同色の和の台は $O(X^{\log_4 3})$。補題 (iv) は合併の順不同・対角込み $r_2>1$ の個数の上界。定理では複数の所定表示数を組み込む。指数の上界は既にこの補題にある。[原著 PDF](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf) |
| Chen (2012), Theorem 1, pp.934–935 | 同じ桁の分割で全非負整数を覆い、順序付き表現数が 2 の整数の自然密度は 1。全点での最大値は別に評価する必要がある。[掲載版](https://doi.org/10.1016/j.crma.2012.10.022) |
| We-Solve, ERDOS-28-A5 と A1, 投稿 TeX | $F_0=0,F_1=1$ とすると、$1\le n<4^m$ で $r(n)\ne2$ の個数は $5\cdot3^{m-1}-F_{2m+1}-2$。集合式では $0,1$ を除く。A1 は $q>1$ の非正規化 $q$ 次モーメントが $\Theta_q((2+2^q)^m)$ と数える。$111\dots1$（四進）では $E+E$ に $2^m$ 通りある。本調査でも整数和を直接数えた。[A5 原稿](https://github.com/We-Solve/research/blob/main/problems/7b/prb_7bd94e8ac27f48c5a39490fcbe3f8613/contributions/con_2cb9dc1c827e454c8e19ccf34cf577db/files/28.tex)・[A1 原稿](https://github.com/We-Solve/research/blob/main/problems/7b/prb_7bd94e8ac27f48c5a39490fcbe3f8613/contributions/con_144fb43e900447b0a3d2714a780bbb82/files/28.tex) |
| de Bruijn の分類、Nathanson による証明、Lemma 7 と Theorem 3 | 非負整数の全点を二色の混合和でちょうど一度ずつ覆う対は、可変基数の桁を各色に割り当てて得られる。初めの二色の桁だけで、同色和では覆えない正密度の剰余類を指定できる。[原文 pp.5–8](https://arxiv.org/pdf/1301.6208) |
| Erdős–Nathanson (1980), Theorem 2, pp.157–159 | 階乗を使う可変基数で各色一個ずつの分解を保証する。二項では複数の順不同表示を持つ目標の個数が全ての固定 $\delta>0$ で $O_\delta(X^{1/2+\delta})$。同じ色を二回使った和の台を数えている。[掲載版](https://doi.org/10.1016/0022-314X%2880%2990048-7) |
| Nešetřil–Serra (2004), Theorems 1, 2 | 各 $n\in A+A$ に、両加数の二進支持の合併の大きさを $n$ の支持の大きさだけの関数で抑える表示が存在する場合、漸近二項基底の $r_A$ は非有界。表現数そのものに対する有界性を仮定していない。[掲載論文](https://www.impan.pl/shop/publication/transaction/download/product/83685) |
| Nešetřil–Serra (2008), §2, Conjecture 2.1 | 全ての十分大きい $X$ で $A(X)\gg\sqrt X$ だけを要求し、有界表現数が可能かを問う密度版。定理9の (17) が成立するなら、一定の閾値を超える高さ集合は、全被覆を検査する前にこの密度版への反例にもなる。$X^{1/2-\delta}$ と平方根規模を区別する理由である。[著者稿の §2](https://kam.mff.cuni.cz/kamserie/clanky/2008/s891.pdf) |
| Albayrak, *Sparse Automatic Sets*, Theorem 74 と証明 | 自動集合で有限次数の基底であれば $r_{S,2}(N)\ge N^\kappa$ が無限回。等長語とその補語をつなぐ。今回の有限幅の式では桁数ごとに異なる機械と増大する幅を許す。[著者の学位論文、Theorem 74](https://uwspace.uwaterloo.ca/bitstreams/a97580ef-1d3d-4237-afab-fc39bc8256e0/download#page=71) |
| Tang–Chen (2006), 主定理・補題2 ／ Ding–Sun–Zhao (2026), Theorems 1.1, 1.3 | 前者は十分大きい各 $m$ の巡回群で全点 $1\le r\le768$、後者は全 $m$ で $128$、特に $8p^2$ で $32$。同じ集合の自然射影を各法の証人に選ぶ条件はない。Tang–Chen 掲載原本・[Ding–Sun–Zhao 著者稿](https://arxiv.org/pdf/2607.06167) |
| Haddad–Helou, *Bases in some additive groups …* (2004) と *Additive bases representations in groups* (2008) ／ Konyagin–Lev, *The Erdős–Turán problem in infinite groups* | 2008 年論文 §1 は奇標数有限体の $K^2$ で順序付き $18$、奇標数など標数 $\ne2$ の体上の無限次元ベクトル空間で $2$ を与える。Konyagin–Lev の無限群定理は $\lvert 2G\rvert=\lvert G\rvert$ と明記された例外のもとで完全基底を与える。奇標数の $\mathbb F_q[t]$ や $\mathbb F_q[[t]]$ の加法群、また $\mathbb Z_p$ 自体に群として適用できる。位数 2 の元ばかりの無限群では、無限集合の対角がすべて 0 を表す。群の定理から整数の高さや通常の繰上がりに関する結論は出ない。[2004 年論文](https://doi.org/10.1016/j.jcta.2004.05.004)・[Haddad–Helou 原文 §1–3](https://math.colgate.edu/~integers/a5cant2005/a5cant2005.pdf)・[Konyagin–Lev 著者稿](https://math.haifa.ac.il/seva/Papers/ErTur.pdf) |
| Jain–Pham–Sawhney–Zakharov, *An explicit economical additive basis* | 明示的な非負整数基底で全点 $r(n)=n^{o(1)}$ の上界。可変の桁長を使う実例で、整数上の対数冪上界までは主張していない。[掲載版](https://doi.org/10.1017/S096354832510014X) |
| Howe–Huffman–Kohlmeyer–Kruer (2026), Theorem 1.1, (2.2), (3.2)–(3.6) | 順位差 $\le5\sqrt{b_i}$、$n\ge16384$ の混合被覆、混合上限 47005。同一段の A は法 $p_k$ の 3 剰余、B は法 $q_k$ の 2 剰余の中にある。両側とも $[p_k^2,263p_k^2]$。この情報から定理9の極限を直接検査できる。[著者稿](https://hexagonmath.org/pdf/2611.00758v1) |

有限体の三放物線自体について、Tang (2010), Lemma 2.3 は同じ係数族を共通の単元倍で書き、全点で順序付き 16 以下、非零差で 11 以下を示す。和の部分は Chen の Lemma 2 に帰属させている。Yang の Lemma 3.1 は全点 18 以下を使い、Theorem 1.1 は正整数側の全被覆と有界な四次平均、および切断最大 $\Theta(X^{1/4})$ を与える。この有限部品の功績と、今回の整数化の評価は別に記した。[Tang 掲載原本](https://doi.org/10.1017/S0004972710000353)・Yang 原稿の保存本

Ding の Theorems 1–3 は、整数上の一意表現基底について、全ての十分大きい $X$ で $|A\cap[-X,X]|\ge X^{1/3}/8$ の例、部分列で $(1/\sqrt2-\varepsilon)\sqrt X$ 以上の例、全ての一意表現基底について $|A\cap[-X,X]|/\sqrt{X/\log X}$ の下極限が有限という結果を与える。従って絶対値による折り返しの切断密度の障害には、符号付き集合の密度から直接得られる先行がある。[Ding 原稿、Theorems 1–3](https://arxiv.org/pdf/2406.06214)

Konstantoulas の Theorem 1 は、二和から漏れる集合の上密度が $1/10$ 未満なら、順序付き $r(n)>5$ が無限回必要とする。Kuang–Wang の Theorem 1.4 は $f(n)\to\infty$, $f(n)=O(\log\log n)$ として $|r(n)-f(n)|=1$ が $X$ までの $O(X^{15/16}\log\log X)$ 個の例外の外で成り立つ構成である。例外での全点上界と、欠けた整数を全て正の二加数で修理した後の上界は別に確かめる必要がある。[Konstantoulas 原著](https://doi.org/10.4064/aa159-4-1)・[Kuang–Wang 著者稿](https://arxiv.org/pdf/2607.16613)

Erdős–Rényi (1960) §8, Theorem 8 は、確率 $c n^{-1/2-\delta}$ で独立に残すと、相異なる二加数の順不同表現数が確率 1 で有界になることを示す。本報告の $0<\delta<1/2$ では点数は $X^{1/2-\delta}$ の定数倍である。本報告でさらに必要なのは、2 冪・3 冪と実区間を同時に指定する (H2)、および固定した順位近接対の共通極限への実現である。[Erdős–Rényi 原著 §8, pp.96–98](https://users.renyi.hu/~p_erdos/1960-02.pdf)・[Pliego の原稿](https://arxiv.org/abs/2405.04154)・[Cilleruelo–Trujillo の原稿](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/infinit2%20B2%5Bg%5D%20sequences.pdf)

## 作業資料のうち証明に使った箇所

- 定理 L の対象は一つの正整数集合、余有限被覆、全ての十分大きい整数での順序付き上界 $C\log n/\log\log n$。BARRIER の履歴依存のピークについて、特定の履歴についての下界を全設計に適用することはできない。定理 L・[BARRIER](../../../erdos-1145/working-notes/fixed-cap-obstructions/BARRIER.md)
- 逆極限については既に、完全射影する有限巡回基底の塔で $\limsup k_j/j\ge1/(3+2\sqrt2)$。これは各有限商での最大値。同資料の定理3では $\mathbb Z_p$ に閉集合を取り、極限における厳密な和を全点で 6 以下にできる。定理4は有限商に対し段数の二乗の上界を与える。有限幅の遷移への障害も既存の補助資料にある。TOWER 定理1 (1b)・ESCAPE §2・[Line 2 の正則列等への拡張](../self-representations/PROOF.md)
- 定理9は相対順位差 $o(a_m)$、混合上限 $K$、混合余有限被覆の三仮定から、二集合に共通な高さ極限 $u_i$ を取る。条件 (17) は「ある部分列・ある $\eta>0$ で $\sum_{0<u_i<\eta}u_i<\infty$」。各箱で有界というだけでは足りない。比較する実際の二集合の放物線・CRT と点の公式は後者 §§2–5 にある。[定理9の全文](../../../erdos-1145/working-notes/fixed-cap-obstructions/QUOTIENT_LIMIT.md)・固定指数の二集合構成
