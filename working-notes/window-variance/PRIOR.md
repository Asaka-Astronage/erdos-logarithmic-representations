# 先行調査

2026-11-29 JST。11:27 に開始、主要原文と手元の先行の照合を11:31までに終えた。最も近い先行は、手元の固定長の Abel 窓分散と、Erdős–Sárközy–Sós の Sidon 和集合の短区間上界だった。今回の差分は、長さを増やせるか、動く区間の実際の平均を引けるか、同じ有限集合の巡回和と整数和を同じ開始点で区別できるかの三点である。

## 探した場所・検索語

|場所|実行した検索・たどったもの|
|---|---|
|arXiv、出版社、著者・研究所の公開原文|“Erdős Fuchs short intervals”, “local sums representation functions”, “sliding short sums”, “R(n+h) - R(n)”, “mean square”, “consecutive representation functions”, “Sárközy Sós”, “Chen Tang”, “Kiss Sándor”, “Newman simplified proof”, “Montgomery Vaughan On the Erdős-Fuchs theorems”。Yan、Yang–Zhao、Dai–Pan の序論・文献から古典の定理に逆引きした。|
|Sidon・有限群・点過程|“Sidon set sumset distribution in intervals”, “On sum sets of Sidon sets II”, “finite groups Erdős Fuchs”, “Ruzsa bounded representation cyclic bases equidistribution variance short intervals”, “number variance sequences additive energy”, “metric pair correlation”, “hyperuniformity additive bases sumset rigidity”。|
|直近60日|10月1日–11月29日（両端を含む）、site:arxiv.org と日付・October/November、representation functions / additive bases / Erdős–Fuchs / Sidon / short intervals / pair correlations を組み合わせた。arXiv 詳細検索の日付指定URLは cache miss。外部インデックスから arXiv 原文を開いて日付・対象を照合した。|

## 開いた原文と、そこで測っている量

- Erdős–Fuchs (1956) 定理1は累積誤差、定理2は固定した水準からの各点の二乗偏差の上極限。弧に台を持つ三角関数の Fourier 係数の正値性を使う。Montgomery–Vaughan の1990年章は出版社の書誌を開き、指数の最終形は Chen–Tang と Yan の原文で照合した。Newman の1979年論文の AMS PDF は403。掲載情報と表示された証明から、有限幾何級数の二乗を掛ける操作を確認した。窓多項式そのものは古典の道具である。[1956年原文](https://www.renyi.hu/~p_erdos/1956-07.pdf)・[Newman](https://doi.org/10.1090/S0002-9939-1979-0532137-X)・[Montgomery–Vaughan](https://doi.org/10.1017/CBO9780511983917.025)
- Chen–Tang の二編は累積表示の点ごとおよび二乗積分を扱う。Dai–Pan の定理1.1、1.3(i) は二列の順位差・計数関数差に条件を置く。一般の二集合の全被覆からだけでは、累積にも窓にも偏差は強制されない。[Chen–Tang 2011](https://www.impan.pl/shop/en/publication/transaction/download/product/82150)・[2012](https://www.impan.pl/shop/en/publication/transaction/download/product/83084)・[Dai–Pan](https://arxiv.org/pdf/1608.08433)
- Erdős–Sárközy–Sós, *On sum sets of Sidon sets*, I は和集合の差・隙間・連続列を調べる。II 定理1はまさに短区間を扱う。有限 Sidon 集合 \(A\subset[1,N]\) について、任意の長さ \(L\) の整数区間で**異なる和の個数**は \(L/2+7\sqrt L\,N^{1/4}\) 未満。対象、極値の向き、平均の取り方が今回と異なる。[I](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf)・[II pp. 223–225](https://users.renyi.hu/~sos/1995_On_Sum_Sets_of_Sidon_Sets_II.pdf)
- Sárközy–Sós の regularity の総説、Chen–Sárközy–Sós–Tang の単調性の論文、Kiss–Sándor (2018) の原文を照合。後者は固定係数列で表現数のシフトの線形結合を扱い、定理1、3の左辺は絶対値の点ごとの上極限。Lev–Sárközy は有限アーベル群上の各点の表現数のばらつきを扱う。[Sárközy–Sós](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf)・[単調性](https://doi.org/10.1017/S0004972700034912)・[Kiss–Sándor](https://arxiv.org/pdf/1804.07560)・[Lev–Sárközy](https://math.haifa.ac.il/seva/Papers/fef.pdf)
- Aistleitner–Larcher–Lewko は整数列を実数倍した小数部分の metric pair correlation。Li–Yesha はその後続で、同じ設定で加法エネルギーの上界から長さ \(L/N\) の窓の number variance が \(L\) に漸近することを示す。今回の列は整数上の重複を含む畳み込みで、ランダムな実数倍がない。Torquato–Stillinger の統計は均質な点過程の窓分散である。下記の整数持ち上げでは空間的な平均密度の傾きも分散に入る。[Aistleitner ほか](https://arxiv.org/pdf/1606.03591)・[Li–Yesha](https://arxiv.org/html/2307.02436)・[Torquato–Stillinger](https://arxiv.org/abs/cond-mat/0311532)
- Ruzsa の *A just basis* の出版社ページで二乗平均有界の基底を確認。証明と数値構成には Tang の原文の補題1、5、6とその結合を使える。*An explicit economical additive basis* §2.1 に Ruzsa の有限放物線構成が明記されている。これらの基底の存在・有界性は既知。[Ruzsa](https://link.springer.com/article/10.1007/BF01302934)・[Tang](https://doi.org/10.1017/S0004972708000075)・[有限巡回構成](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/an-explicit-economical-additive-basis/F749896F8A541F7CF51238D198C9B064)
- 手元の旧定理7の証明にはすでに、固定 \(L\)、有界 \(r,d\) で Abel 窓分散 \(V_L\ge\mu\sum_{e,f}p_ep_f(L-|e-f|)_+\) がある。旧定理9等の局所結果、直前の未査読稿の通常切断 \(L=1\) も先行として扱った。直前稿の査読では、周期108の特定モデルの排除に分散改善が必要という記述に訂正がある。旧定理7・直前稿の査読・直前稿

## 直近の原文

- 10月26日投稿 Carter–O'Bryant–Tao は、Sidon 集合・Golomb ruler そのものの直径と位置分布を自己相関で評価する。[原文](https://arxiv.org/html/2610.36207v1)
- 11月21日 Guo–Yan は多重和の累積近似の逆問題。11月23日 Yan 定理1.2、系1.3は二乗累積誤差の指数重み・通常切断を与える。今回必要な、二つの近い端点の誤差の共分散までは指定しない。[Guo–Yan](https://arxiv.org/html/2611.28733v1)・[Yan](https://arxiv.org/html/2611.30890v1)
- 指定の Yang–Zhao は9月23日投稿で期間外。定理1.1はある一集合について \(R(N)=\pi N/4+O(N^{1/4}\sqrt{\log N})\)。この上界から二端点を引くと \(L\le N\) で \(V_N(L)\ll\sqrt N\log N\)。その集合に全被覆の仮定はない。[原文](https://arxiv.org/html/2609.27673v1)

## 見つからなかったこと・調査の限界

照合した原文では、任意の位数2基底について、増大する指定窓長と局所標本平均を同時に扱った[定理1](THEOREM.md) の形の分散下界、または有界な巡回基底の同じ標準代表について整数和との正規化窓分散の差を定量化した定理は見つからなかった。索引の網羅性、未取得の本文、非公開原稿について未発表・優先性を判断しない。Sidon の短区間定理、固定長 Abel 下界、窓核の使用には先行がある。
