# 先行確認（2026-11-29 JST、線3）

## 調べた対象と結果

| 原典 | この報告との接点 |
|---|---|
| [Nathanson, Generalized additive bases, König’s lemma, and the Erdős–Turán conjecture](https://arxiv.org/abs/math/0302155) | 固定開始点の有限接頭辞と無限枝の関係 |
| [Grekos–Haddad–Helou–Pihko](https://www.sciencedirect.com/science/article/pii/S0022314X03001082) と [Borwein–Choi–Chu](https://www.sfu.ca/~schoia/paper/erdos.pdf) | 完全基底の順序つき表現数、有限木の比較。両色一致の校正では地元の計算記録を併用 |
| [Howe–Huffman–Kohlmeyer–Kruer, Balanced additive complements](https://hexagonmath.org/pdf/2611.00758v1) と[著者リポジトリ](https://github.com/Ghuffy1/erdos-1145) | 2集合、余有限被覆、有界な交差表現、平方根サイズの順位差。二色それぞれに自己表現上限を課す問題との比較 |
| [Nathanson, Additive systems and a theorem of de Bruijn](https://arxiv.org/abs/1301.6208) | 完全一意表示と混合基数。有限接頭辞から因子を外す証明の背景 |
| [Benevides ら, Additive properties of a pair of sequences](https://www.impan.pl/shop/en/publication/transaction/download/product/82235?download.pdf=) | co-Sidon と完全 co-Sidon。Proposition 5 の等間隔の構成は本稿の 4g² 達成対と色交換後に同じ。Proposition 11 は完全ブロック反復、Theorem 12 は無限完全対の交互桁分類。今回の被覆は最終ブロックの途中で終わり、被覆範囲外にも和を許す |
| [Erdős Problem a Day, #1145 §5](https://www.erdosproblemaday.com/report/1145) | 自サイトの計算。完全タイル U⊕V=[0,m²) で上位半分の順位の**比**を最適化し、m≤30 を列挙。極値分類の低位タイル数と照合すると、本稿の対称上限 m=2,…,16 の極値数（色交換を除く）は同サイトの順序つき完全タイル数に全て一致した |
| [van Doorn–Liu–Tang, §5.1](https://arxiv.org/html/2610.35027v1#S5.SS1) | 有限巡回タイルを下位桁として有限欠落を持たせる構成を明記。最終的一意性から同論文の almost perfect 性が従うかは未決と記す。法15の観察はこの既出の型に該当する |
| [Łaba–Londner](https://arxiv.org/abs/2106.14042) | 巡回タイルのマスク多項式・円分因子。固定欠落域と整数上の自己上限を課す補題の比較 |
| [Erdős–Turán, On a problem of Sidon](https://old.renyi.hu/~p_erdos/1944-02.pdf)、[Nowik, On the Sidon ideal, Theorem 1](https://math.colgate.edu/~integers/z91/z91.pdf)、手元の定理4,14,15 | 同一変位の二順位の交換、弱 Sidon の短い差の計数、K=1 での順位幅に関する非鋭い線形上界が背景。K≤3 の変位の色分けと有限端点の明示式を照合 |
| [Martin–O’Bryant, Constructions of Generalized Sidon Sets](https://arxiv.org/abs/math/0408081) | Sidon 集合の複数コピーを組み合わせる有限構成との比較。二点・三点ブロックの起点の補題はラベルを直接数えた。無限列の密度には上の Benevides ら Theorem 8 を使用 |
| [Peng–Tesoro–Timmons, Bounds for generalized Sidon sets](https://arxiv.org/abs/1311.2985) | 小集合の多数の平行移動を禁じる C_h[g] の密度上界を扱う。本稿で固定変位から抽出する弱 Sidon の色では各正の差が高々2回で、この用語では C₂[3] に入る。本稿の入力は二色の混合和または一色の順序なし自己和の上限 |
| [Plasma AI のリポジトリ](https://github.com/plasma-ai/erdos) と地元の先行調査 | #1145 の一意表示・平均1・階段状配置に関する既存メモの所在を確認。これらに部分結果の先取性を帰属させる調査は未実施 |

英語一般 Web と GitHub、arXiv、hexagon、Zenodo 限定で、直近60日（after:2026-09-29）および日付指定なしを確認した。主な検索語は “Erdős–Turán conjecture”, “Erdős 28”, “B_2[g] sequence dense”, “finite Sidon pairs unique additive representation initial interval”, “co-Sidon additive complements bounded self sums”, “mixed radix finite prefix”, “rank gap unique additive complements”。禁止ドメインは開いていない。Hexagon の abs ページは取得不能だったため同じ版の PDF を確認した。Zenodo と GitHub はサイト限定 Web 索引も使ったため、非索引の預託物・コードの検索は尽くしていない。

5gh の端点、同数順位の 4d 上界、(2,2) の二色端点表を同じ仮定で述べた原典は、この速査では確認できなかった。既存の混合基数分類・4g² 達成例との重なりは上記の通りで、新規性の断定はしていない。

交差上限3の補題について “additive complements at most three”, “balanced additive complements bounded distance weak Sidon”, “finite union Sidon lower density”, “rank displacement root logarithm” で英語文献を追加照合した。Nowik の Theorem 1 は弱 Sidon の有限和集合を Sidon の有限和集合とみなせることを述べる。本稿は弱 Sidon の正の差を直接数えた。手元の指数担当による一般 K の窓評価と D(X) の定義を合わせた。混合 K≤3 の同じ有限式・対数下界の先取性は未確定。[Nowik](https://math.colgate.edu/~integers/z91/z91.pdf)・指数担当の窓評価
