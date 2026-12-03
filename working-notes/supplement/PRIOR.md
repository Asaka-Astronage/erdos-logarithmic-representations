# 先行調査　整数の桁、混合表現数、順位差

**最も近い三つの結果は、それぞれ別の仮定を使う。** Kiss–Sándor は同順位差から二つの自己表現関数を比較する。Nešetřil–Serra は二進支持で制限された自己基底について Erdős–Turán を証明する。Biswas ほかは固定 Hamming 重みの全層について、繰り上がりを含む巡回和のエネルギーを求める。今回の「任意の中心・任意の部分集合・有界な混合表現・実順位差」の定理と同じ文面、またはそのまま適用できる定理は、今回開いた原文には見つからなかった。優先権についての結論は保留する。

## 調べ方

2026-11-29 日本時間。09:11 から 09:17 までの間にウェブ検索・論文検索と原文取得を行い、残りは手元の原稿と定理の仮定を突き合わせた。検索結果から arXiv の本文、Cambridge、IMPAN、JTNB、Waterloo の機関リポジトリ、Rényi 研究所、著者の公開 PDF に進んだ。禁止されたサイトへの取得は行っていない。

| 探したもの | 検索語（主な組合せ） |
|---|---|
| 問題と実順位 | Erdős Turán additive bases entropy digit restrictions, Erdős Sárközy balanced additive complements, representation functions distance between two sets Kiss Sándor, logarithmic representation Erdős |
| 二進桁 | Sidon sets Hamming balls binary digits digit sum, additive energy Hamming slice cyclic group carries, restricted digits additive energy, binary support bounded asymptotic basis, automatic sets Erdős–Turán |
| 手法 | entropy Sidon sets bounded representations large sieve, Chang inequality entropy Fourier, binary coin tossing convolution powers digit bias, inverse theorem dyadic measures norms convolutions |
| 巡回基底と比較 | modular thin bases bounded representation number, Konyagin Lev perfect additive bases, Singer difference sets original, Ruzsa A just basis, Tang A note on a result of Ruzsa II |

## 近い定理と仮定の違い

1. **順位に関する先行。原文確認。** Kiss–Sándor の補題 1。正整数の増加列について、\(R_A\) は \(i\le j\) の自己和、\(s_A(x)=\max_{n\le x}R_A(n)\)、\(d=d_{A,B}(x)\) は \(\min(a_i,b_i)\le x\) での \(|a_i-b_i|\) の最大値である。補題は \(s_A(x-2d)/(4d+1)\le s_B(x)\le(4d+1)s_A(x+2d)\) と比較する。ピークを近くの和に移す原理は先行がある。今回の一方の入力だけを移す計数も、この原理の直接の変形として扱った。[論文、補題 1](https://arxiv.org/pdf/1504.07411)
2. **二進支持に関する Erdős–Turán の先行。原文確認。** Nešetřil–Serra (2004) 定理 1。\(S(x)\) を 1 の桁の位置集合とする。二項の漸近基底 \(A\) について、ある関数 \(f\) が存在し、各 \(n\in A+A\) が \(|S(x)\cup S(y)|\le f(|S(n)|)\) を満たす \(x,y\in A,\ x+y=n\) を持つなら、自己表現数の上極限は無限。各和に都合のよい表現を要求する仮定と、尺度別のハミング球に何点あるかを測る仮定は異なる。Albayrak の学位論文の定理 74 は、\(k\ge2\)、\(k\)-automatic な \(S\subset\mathbb N\) がある \(d\ge2\) の加法基底なら、ある \(\kappa>0\) で \(r_{S,2}(N)\ge N^\kappa\) が無限回成り立つというもの。今回の二列には有限オートマトンによる記述を課していない。[Nešetřil–Serra 本文](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)・[Albayrak 本文](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a97580ef-1d3d-4237-afab-fc39bc8256e0/content)
3. **桁と整数の加法エネルギー。原文確認。** Biswas–Hwang–Maji–Shkredov–Ye (2026) の定理 3 は \(n\ge3,\ R=\mathbb Z/(2^n-1)\)、標準代表の重み \(w\in\{0,\ldots,n-1\}\) の全層 \(S_w\) に対し \(\mathcal E_R(S_w)=|S_w|^4/|R|+O(|R|^3n^{-3})\) を一様に与える。巡回する繰り上がりを計数しており、符号語の XOR と整数和を区別する点も近い。今回は法 \(2^n\) 上の任意の分布の各桁の偏りを、差の衝突確率から抑える。全層の主項・誤差だけでは部分集合に必要な下界は出ない。Green の restricted digits 論文の命題 2.4 は、中心化した \(b\) 進表示（\(b\ge3\)）の非零桁が高々 \(r\) 個の集合 \(A\) に \(\mathcal E(A)\le(2b)^{4r}|A|^2\) という上界を与える。[Biswas ほか、原稿](https://arxiv.org/pdf/2609.08056)・[Green、原論文](https://www.cambridge.org/core/journals/compositio-mathematica/article/warings-problem-with-restricted-digits/B420E32837C357E2D5D31D69EBB77DFD)
4. **有界表現へのエントロピー法には先行がある。原文確認。** Croot–Mao–Pohoata–Sheffer–Yip (2026) は複数の素数の剰余情報をまとめる不等式（補題 3.2）を使う。定理 1.6 は最初の \(N\) 個の平方数の部分集合 \(A\) が \(B_2[g]\)（順序を除く自己和表現が \(g\) 以下）なら、絶対定数 \(c>0\) で \(|A|\ll g^{1/4}N\exp(-c\log N/\log\log N)\) とする。CRT・エントロピー・有界表現の組合せを新規とはしない。本稿の CRT 式には非一定の順位変位のエントロピーが入る。[定理 1.6・補題 3.2](https://arxiv.org/pdf/2606.17487)
5. **Fourier 一様性。原文確認。** Ortega–Prendiville の定理 1.2 は Sidon 集合 \(S\subset[N]\) について \(\|\widehat{1_S}-(|S|/N)\widehat{1_{[N]}}\|_\infty\ll\sqrt N\,(\big||S|/\sqrt N-1\big|+N^{-1/6})^{1/2}\)。極値サイズに近いときに効く。今回の集合は \(c\sqrt N\) 個でもよく、自己 Sidon も仮定しない。Impagliazzo–Moore–Russell の補題 1（Chang の不等式の情報理論的証明）は Boolean cube 上の密度 \(\rho\) の集合で一次 Fourier 係数の平方和を \(2\rho^2\log(1/\rho)\) で抑える。基準量は元の密度である。Shmerkin の定理 2.1 は離散化実直線上で畳み込みの \(\ell^q\) ノルムが入力のそれに近いときの構造を扱う。これらを本稿の四乗評価のブラックボックスには使っていない。[Ortega–Prendiville](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1239.pdf)・[Impagliazzo–Moore–Russell](https://arxiv.org/pdf/1205.0263)・[Shmerkin](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf)
6. **独立な偏り桁。原文確認。** Brown–Williamson (1987) は固定 \(p\ne1/2,\ 0<p<1\) の独立二進桁で得る \([0,1]\) 上の測度を扱い、正測度 Borel 集合のある有限反復和が区間を含むことを示す。冒頭には畳み込み冪の特異性も記されている。本稿の指数の限界例は有限長で \(p\) が長さとともに \(1/2\) に近づく。[原論文](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/989EE178036166D24F79FEDF16A72965/S1446788700029347a.pdf/coin-tossing-and-sum-sets.pdf)

## 入力として使った原典、比較に留めた結果

- **Tang の定理 1.1。原文確認。** 非負整数の二項漸近基底 \(T_0\) が存在し、全ての整数 \(N\ge7.628517798\cdot10^{27}\) で \(\sum_{n\le N}\sigma_{T_0}(n)^2\le1\,069\,693\,154\,N\)。\(\sigma\) の定義は順序付き。反射例で使う外部入力はこれだけで、曲線の整数段を種にすれば同じ反射例を内部でも作れる。Ruzsa の *A just basis* は出版社要旨を開いたが **本文未照合**。平方平均有界な自己基底の存在は既知で、再証明を「当たり」に含めない。[Tang 本文](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4CF73C55F601E88C1E2A95792322E2BD/S0004972710000353a.pdf/note_on_a_result_of_ruzsa_ii.pdf)・[Ruzsa 出版社要旨](https://link.springer.com/article/10.1007/BF01302934)
- **情報量の規約。原文確認。** 有限分布の \(H=-\sum p\log p\)、連鎖律と独立な場合の加法性は Shannon §6、\(H_2=-\log\sum p^2\) は Rényi (1.21) の次数 2。本稿では対数の凹性、積分布との KL の非負性、有限群の文字の直交から必要な不等式を導く。Shannon エントロピーと次数 2 の間で不等号を逆用していない。[Shannon](https://academicweb.nd.edu/~powers/ame.20231/shannon1948a.pdf)・[Rényi](https://static.renyi.hu/renyi_cikkek/1961_on_measures_of_entropy_and_information.pdf)
- **近接した余有限混合対と自己基底。原文確認。** Howe–Huffman–Kohlmeyer–Kruer の定理 1.1 は全 \(i\) で \(|a_i-b_i|\le5\sqrt{b_i}\)、全 \(n\ge16384\) を被覆、全整数で混合上限 47005 を同時に与える。Jain–Pham–Sawhney–Zakharov の定理 1.1 は一つの自己基底で大きい \(n\) に対して \(1\le r_{A,A}(n)\le C n^{c/\log\log n}\) を与える。表現数に小さい冪を許す結果であり、固定 \(K\) の混合対の順位差に小さい冪を許す問題とは量化が違う。[Howe ほか](https://hexagonmath.org/pdf/2611.00758v1)・[Jain ほか](https://arxiv.org/pdf/2405.08650)
- **局所有限群と対数強化。原文確認。** Konyagin–Lev の定理 1(i) は無限可換群 \(G\) で \(|2G|=|G|\)、指数 3 の群と位数 2 の群の直和でないとき、順序を除いて全元を一意に表す基底があるとする。奇数位数の巡回群の増大合併にも適用できる。合併群での存在自体は既知。各有限段への正確な制限や整数ラベルの近接をこの存在定理は主張していない。Erdős (1989) p.181 の式 (2) は自己漸近基底で \(\limsup r(n)/\log n>0\) とする予想。通常の非有界性より強い。[Konyagin–Lev](https://math.haifa.ac.il/seva/Papers/ErTur.pdf)・[Erdős 原文](https://www.renyi.hu/~p_erdos/1989-33.pdf)
- Singer (1938) の AMS 原文 PDF は取得時に 403、**本文未照合**。射影直線の差一意性は前回の曲線稿 §2 の二直線の交点から直接証明できる。本稿の定理にこの未照合引用への依存はない。[書誌 DOI](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

## 指定された研究ノート内の先行

- **任意の正の固定指数。原稿を確認。** 手元の清書の定理 2 は \(\forall e>0\ \exists A_e,B_e,K_e,c_e\) で余有限被覆、全ての混合表現数が \(K_e\) 以下、全順位差が \(c_e\min(a_i,b_i)^e\) 以下となる。従って \(K\) に依存しない一つの正指数を、全ての余有限混合対で無条件に強制することはこの材料と両立しない。一対を固定して全 \(e>0\) を同時に扱う段階が残る。今回は同原稿の長い構成全体の独立再証明は行っておらず、この比較では指定材料の定理を入力とする。清書、定理 2 と §5
- **一般の順位移送と小さい \(K\)。本文・証明を確認。** 自己和の一方の項を同順位の相手に移す計数と \(O(1)\) の同値性は既に TRANSFER の定理 1 にある。\(g_A(x)=\max_{a_i\le x}|a_i-b_i|=o(x)\) と余有限被覆のもと、\(K=1\) なら \(g_A(x)\gg\sqrt x\)、\(K\le3\) なら \(g_A(x)\gg\sqrt{\log x}\) が全ての十分大きい \(x\) で成り立つ。後者の証明では同変位類内の同一正差の辺が 3 本あれば端点の重ならない 2 本があり、同一和の順序付き 4 表現が生じることを使う。\(K\ge4\) にはこのステップが及ばない。[TRANSFER §§1–2](../../../erdos-1145/working-notes/rank-gap-transfer/TRANSFER.md)・[NECESSARY §4](../../../erdos-1145/working-notes/rank-gap-transfer/NECESSARY.md)
- **塔と情報量。原稿を確認。** 読む因子が互いに素なときの射影支持の積評価、失う因子が互いに素なときの条件付きエントロピーの評価は、いずれも前の塔ノートにある。整数の同順位変位を条件づける旧稿の式は、その比較対象を明示して使う。今回の dyadic なビットは同じ素数 2 の冪を共有する。ESCAPE、式 (5a)・AXIOMS、式 (D)

今回の「当たり」は、[証明](PROOF.md) に導出を収めた局所的な個数評価と、その仮定での境界例を中心とする。引用のある道具、基底の存在定理、標準的なピークの移し替えは独立の新結果には数えない。

調査後に得た定理 5.2 では、有限体上の放物線 \((i,i^2)\) の自己和を二次方程式で数える古典的な Sidon 構成と、ビット位置を分けた一意和を部品に使った。成果に数えたのは、同じ余有限対の実順位で 60% の境界例を無限回実現しながら、全ての整数の混合表現数を 3 以下に保つ組合せである。この具体的な段の設計は検索時間の終了後に完成したため、構成法そのものを対象とする追加の文献検索は行っていない。
