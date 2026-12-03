# 先行調査

2026年11月29日、日本時間13:45から13:56頃まで。最重要の照合結果は、Grekos・Haddad・Helou・Pihko（2007）の**系3.5が、依頼の順序付き表現数と一致する**こと。最終周期の場合の非存在は既知である。また定数列に対する平均二乗誤差の下界も、Erdős–Fuchs（1956）の定理2までさかのぼる。

## 探した場所と検索語

英語のウェブ検索から、IMPAN、Rényi 研究所の論文アーカイブ、NUMDAM、arXiv、大学の機関リポジトリ・著者公開版、学会誌の掲載ページへ進んだ。指定された IDEAS.md は候補3・4と三角関数の記述を参照した。

| 検索の入口 | 追加した語・調べた対象 |
|---|---|
| “periodic representation function”, “eventually periodic r_A” | ordered pairs, periodic from some point on, Grekos, Haddad, Helou, Pihko, Nathanson |
| “Erdős–Turán rational generating function” | Newman polynomial, Dubickas, Sándor, rational square root, rationality of finite-valued power series |
| “Szegő theorem additive basis”, “natural boundary additive basis” | strong natural boundary, Duffin–Schaeffer, Boas, Breuer–Simon |
| “theta series basis representation function bounded” | binary quadratic forms, Bernays, sums of two quadratic polynomials, weight one, lacunary modular forms, divisibility modulo $m$ |
| 非周期部分の比較 | mean square approximation, periodic comparison, varying period, positive proportion, Hamming distance, almost periodic, shifted representation functions, Erdős–Fuchs second theorem, finite groups |
| 余弦和と特殊クラス | Littlewood, Konyagin, McGehee–Pigno–Smith, Chowla, Bourgain, Ruzsa, Sanders, Ingham–Beurling, automatic additive basis, generalized Sidon subsets of squares |

## 開いて内容を確認した原文

### 表現数の周期性と近似

| 原文 | 照合した内容 |
|---|---|
| [Grekos・Haddad・Helou・Pihko, *Representation functions, Sidon sets and bases*](https://www.impan.pl/shop/en/publication/transaction/download/product/83263) | §2で順序付きと定義。補題3.1は等差数列の長さと最大表現数、補題3.3は対角と奇偶、系3.5は最終周期性の排除。定理3.6は二つの値と $-1$ 方向の制約も扱う。 |
| [Erdős–Fuchs, *On a problem of additive number theory*](https://users.renyi.hu/~p_erdos/1956-07.pdf) | 定理1は累積表現数の直線からのずれ。定理2は固定定数 $c$ に対する個々の表現数との平均二乗誤差の正の上極限で、論文は三つの数え方を区別する。 |
| [Sándor, *A note on a conjecture of Erdős–Turán*](https://math.colgate.edu/~integers/i30/i30.pdf) | 定理1の結論は $\limsup r=V<\infty$ のとき $\liminf r\le(\sqrt V-1)^2$。証明では $f^2-C/(1-z)$ の円周 $L^1$、Parseval、Cauchy–Schwarz を比較する。THEOREM.md の定理1の証明に最も近い。 |
| [Lev・Sárközy, *An Erdős–Fuchs type theorem for finite groups*](https://math.haifa.ac.il/seva/Papers/fef.pdf?csrt=9261538363846573869) | 序論に古典的な平均二乗の定理B、定理1に有限アーベル群上で任意の定数からの平方偏差の下界。有限群では和が折り返す。今回の評価は非負整数の先頭 $N$ 項で、比較相手も動く。 |
| [Nathanson, *Representation functions of sequences in additive number theory*](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1978-35.pdf) | 別々の集合の表現数が最終的に等しい場合を扱う。有限集合上の線形漸化式から周期性を導く部分を確認した。 |
| [Dubickas, *A basis of finite and infinite sets with small representation function*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i1p6/pdf/) | 無限基底での対数上界、有限の 0/1 多項式の平方で全係数が正のときの高さ、相反多項式の追加制約。 |
| [Chen・Sárközy・Sós・Tang, *On the monotonicity properties of additive representation functions*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EC7578240BDFACA1C7F56114DD2DA2D8/S0004972700034912a.pdf/on_the_monotonicity_properties_of_additive_representation_functions.pdf) ・ [Chen・Tang, *A generalization of the classical circle problem*](https://www.impan.pl/shop/en/publication/transaction/download/product/83084) | 前者は複数の数え方での単調性、後者は累積表現数の平均二乗等。固定定数・累積誤差・今回の係数の誤差を区別した。 |
| [Sárközy・Sós, *On additive representation functions*](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf) ・ [Kiss・Niu・Sándor ほか, *On Sárközy-Sós Theorem related to representation functions*](https://arxiv.org/html/2607.03336v1) | 表現数の値分布と例外集合。後者の定理Bは Chen–Tang による、順序を入れない表現数が指定された値を所定の密度で取る基底の構成。例外での値の上限は仮定しない。 |
| [Yan・Chen, *On the weighted sum of consecutive values of an additive representation function*](https://publi.math.unideb.hu/paper/2314/download/10_5486_PMD_2019_8388.pdf) | 冒頭で Kiss–Sándor の固定した係数列によるシフトの一次結合と指示関数の変化箇所の関係を整理し、一つの評価を改良。固定シフトでの上極限と、THEOREM.md 定理2の全短シフトにわたる不一致の個数は異なる結論。 |
| [Sándor, *Additive representation functions and discrete convolutions*](https://arxiv.org/html/2009.03392) ・ [Sándor・Yang, *On some properties of representation functions related to the Erdős–Turán conjecture*](https://real.mtak.hu/85708/1/On%20some%20properties%20of%20representation%20function.pdf) | 前者の比較対象は非負列の自己畳み込み、後者は主に有限群での未表現元数や各値の個数。 |
| [Konstantoulas, *Lower bounds for a conjecture of Erdős and Turán*](https://www.impan.pl/shop/publication/transaction/download/product/82814) | 定理1は未表現整数の上密度が $1/10$ 未満なら $r(n)>5$ が無限回起こるという結果。生成関数の特異点近くを利用する。 |
| [Nešetřil・Serra, *The Erdős–Turán property for a class of bases*](https://www.impan.pl/shop/en/publication/transaction/download/product/83685) ・ [同, *On a conjecture of Erdős and Turán for additive basis*](https://iti.mff.cuni.cz/series/2008/409.pdf) | 前者は順序付きで、計数関数の平方根尺度と構成的な基底のクラスを扱う。後者は順序なしで、薄い基底、平均と Ruzsa の例などを概観する。 |

### 自然境界と三角関数

- Breuer–Simon の定理5.1とその注記。有限値係数の場合について、自然境界を Szegő、各扇形での非有界性を Duffin–Schaeffer、強い自然境界を Boas に帰している。[原文 §5](https://web.ma.utexas.edu/mp_arc/c/10/10-29.pdf)
- McGehee–Pigno–Smith は掲載記録を確認。Littlewood の下界と Konyagin の独立な証明の位置づけは、Chowla の問題に多項式下界を与える Jin・Milojević・Tomon・Zhang の原文の序論とも照合した。[掲載記録](https://annals.math.princeton.edu/1981/113-3/p09) ・ [Jin ほか、定理1.1](https://aleksa-milojevic.github.io/publications/Chowla.pdf)
- Ruzsa の定理1と序論の Bourgain との比較を確認。Sanders の論文は有限対称集合と部分群の構造を扱う。Sanders の有限群・正密度の結論を、そのまま整数の薄い集合に移していない。[Ruzsa 原文](https://www.impan.pl/shop/en/publication/transaction/download/product/82437) ・ [Sanders 原文](https://arxiv.org/pdf/0807.5104)
- Barhoumi・Komornik・Mehrenberger の定理1.1と、そのスカラーの場合の解説を確認。周波数の一様上密度が0なら任意の正の長さの区間で二乗積分に下界がある。SZEGO.md の円弧での評価に使った。[原論文](https://www.i2m.univ-amu.fr/perso/mehrenberg.m/BarKoMe10.pdf) ・ [Komornik、定理2.1](https://www.sbai.uniroma1.it/~sandra.carillo/PAPER10_Komornik.pdf)

### テータ級数と特殊な基底

- Deligne–Serre の重さ1の原論文、および Serre の定理4.2(i)・4.7(i)。特に前者の対応を一般の指示級数に適用することと、後者の非零係数の個数の定理を本物の保型形式に適用することを区別した。[Deligne–Serre](https://numdam.org/item/10.24033/asens.1277.pdf) ・ [Serre、§4](https://www.numdam.org/item/SDPP_1974-1975__16_1_A15_0.pdf)
- Blomer–Granville の §1と Clark・Pollack・Rouse・Thompson の序論。正定値二元形式の値を重複なしで数える Landau–Bernays の評価と、三変数以上で密度が正となる場合を照合した。[Blomer–Granville](https://dms.umontreal.ca/~andrew/PDF/quadraticforms.pdf) ・ [Clark ほか](https://www.pollack-math.net/CPRT.pdf)
- Croot・Mao・Pohoata・Sheffer・Yip の §1.3、および Bosio・Riblet・Tarr の序論。平方数の中の有界表現集合そのものが研究対象であり、THETA.md の単純な対の計数はその文脈の初等的評価である。[Croot ほか](https://arxiv.org/html/2606.17487v2) ・ [Bosio ほか](https://arxiv.org/abs/2607.02728)
- Albayrak の博士論文第5章、定理74。有限の位数の基底である $k$-自動集合なら、二項表現数が無限に多くの $N$ で $N^\kappa$ 以上に達する。THETA.md で扱う二平方和の値集合は、どの底でも自動集合にはならない。[Albayrak 原文](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a97580ef-1d3d-4237-afab-fc39bc8256e0/content)

## 見つからなかったこと・確認の限界

- 任意の位数2の基底について、周期 $q\le\delta_U N$ と一周期の列を $N$ ごとに選べ、平均二乗だけを抑えた比較列から全ての大きな $N$ で正の距離が残る、という THEOREM.md の定理1と同じ主張は、上記で確認した範囲には見当たらなかった。固定定数の場合、積分の基本手法、最終的な完全一致の排除には明瞭な先行結果がある。
- 有界表現集合での (5) の重み付き差分不等式、そこから出る全 $q\le\eta_K N$ での正の割合の不一致と同じ形も確認できなかった。シフトの文献は大きい。文献中に別の形で含まれている可能性は残る。
- Szegő の原論文を含む Göttingen の合冊PDFは取得サイズ上限に達した。Szegő・Boas の帰属は Breuer–Simon の定理と注記で確認した。Montgomery–Vaughan の著者公開スキャンは本文テキストを抽出できず、累積誤差の対数因子を除く定理を Chen–Tang の記述で照合した。Nešetřil–Serra の半群論文の UPC 版は 403 で、上記二本の全文を照合の中心とした。[Montgomery–Vaughan 書誌・公開版](https://personal.science.psu.edu/rcv4/personal/Publications/EF90.pdf) ・ [Chen–Tang、序論](https://www.impan.pl/shop/en/publication/transaction/download/product/83084)
- 任意の薄い集合の指示級数がテータ級数になるという結果や、自然境界と実軸上の平方根成長だけで ET の矛盾を得る結果は確認できなかった。先行例の不在を証明したという意味ではない。
