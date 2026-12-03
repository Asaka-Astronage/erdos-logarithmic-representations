# 先行調査　2026-11-29 JST


## 開いた原文と、計算で比較する量

* Grekos–Haddad–Helou–Pihko, JNT 102 (2003), 339–352。自然数は 0 を含み、基底は全ての自然数を覆う。直積の順序対を数え、対角は 1 回。有限基底は B⊆[0,x], [0,x]⊆B+B。§§2–3, 6 の r(x) は各 B について和を [0,x] に限った最大の最小値、t(x) は全ての和の最大の最小値。§6 は Maple で有限基底を調べ、最適基底・例・関数値を報告する。r(69)=5, r(70)=6、t(59)=5, t(60)=6。掲載された値 6 の範囲はそれぞれ 70–233, 60–223。従って完全基底の sup は 6 以上。§6.6 では要素数 14 の値は 5、15 の値は 6。節点ごとの証明書は提示されていない。出版社の本文リクエストは 403、同じ論文のページ番号付き全文を別の公開コピーで読んだ。[原文 §§6.1–6.6](https://www.academia.edu/95519848/On_the_Erd%C5%91s_Tur%C3%A1n_conjecture)・[DOI](https://doi.org/10.1016/S0022-314X%2803%2900108-2)
* Borwein–Choi–Chu, Math. Comp. 75 (2006), 475–484。定理1.1 は非負整数係数 f に対し f² の係数 b_i が全て正なら sup b_i≥8。台の指示関数に替えても正の係数の位置は保たれ、係数は増加しない。0,1 とも必須。異なる元は順序の交換で 2 回、a+a は 1 回。最大元までを被覆し、全ての和で上限を守る多項式に、最初の欠落以下の次の指数を追加する。既存係数の増分で枝を落とす。k=5,6,7 の総数は 6,355、11,482,910,373、1,268,361,281,038。最大次数は 52,264,328、最大項数は 14,35,41。最大次数と連続被覆端を区別する。k=7 は E₆ の 65 接頭辞から XGrid の G4 65台で約1か月。k=8 は1時間の試行による項数≥70のみ。§2 は有限追加で「何らかの定数による有界性」が保たれることを使う。固定値 7 の保存や limsup≥8 は定理1.1 の結論に含まれない。[原文 定理1.1、補題2.4–2.6、§3・表1–3](https://www.sfu.ca/~schoia/paper/erdos.pdf)・[出版版 DOI](https://doi.org/10.1090/S0025-5718-05-01777-1)

## 探した場所と見つかった関連結果

* 自然数の漸近基底では Konstantoulas が欠落集合 E の上密度 D(E)<1/10 から limsup r>5 を証明。Li–Zhang の定理1が閾値を 7/32 に改善し、定理3は表現数4の層の下 Abel 密度 >1/16+3D(E) という追加仮定の下で limsup r>7。引用文献の序論には BCC を limsup と書くものもあるため、比較には上記原典の sup を採った。[Konstantoulas 原文](https://www.impan.pl/shop/publication/transaction/download/product/82814)・[Li–Zhang 原文](https://arxiv.org/html/2605.30922v1)
* Chen による全基底で r=2 の集合が密度1となる構成、Ruzsa の二乗平均有界を巡る Tang、Chen–Yang の結果を確認。Dubickas は有限集合・多項式の平方の高さや小さい表現数を持つ構成を扱う。2024–26 の arXiv・関連論文を著者名、additive basis、representation function、lower bound、計算・SAT で検索した。Jain–Pham–Sawhney–Zakharov は任意の ε>0 に対して r(n)=o(n^ε) の明示的全基底を与える。[Chen 原文・参考文献](https://www.numdam.org/item/CRMATH_2012__350_21-22_933_0.pdf)・[Dubickas 2008](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol03/no2/Dub08-2.pdf)・[Dubickas 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i1p6/pdf/)・[Jain ほか](https://doi.org/10.1017/S096354832510014X)
* 有限巡回群の Ruzsa 数について Tang–Chen、Chen の上界、Sándor–Yang の m≥36 での下界 6 と m≤35 の表、その続編の穴の個数の評価を確認。Ding–Zhao の一様上界 192 は Ding–Sun–Zhao (2026) により 128。Ding ほか (2026) は m≤100 の値と隣接差の評価を報告。合同類で和を同一視するため自然数の接頭辞への下界の移植には別証明が要る。[Sándor–Yang I](https://arxiv.org/abs/1612.08722)・[同 II](https://arxiv.org/abs/1705.03316)・[Ding–Zhao](https://arxiv.org/abs/2307.12311)・[2026年6月](https://arxiv.org/abs/2606.11069)・[2026年7月](https://arxiv.org/abs/2607.06167)
* 被引用の一覧として両論文の ResearchGate と出版社・書誌レコードを検索。BCC の一覧には巡回群の平均量なども含まれる。GHHP の一覧は検索表示まで。OpenAlex DOI API は本文を取得できず、被引用全件の精査はできていない。[BCC 被引用](https://www.researchgate.net/publication/220576325_An_old_conjecture_of_Erdos-Turan_on_additive_bases)・[GHHP 被引用](https://www.researchgate.net/publication/238854898_On_the_Erdos-Turan_conjecture)
* GitHub で erdos-turan、"additive basis"、"representation function" SAT、"additive basis" SAT をリポジトリ名・説明から検索し、サイト指定ウェブ検索も併用。前二検索には別の Turán 問題、表現のエネルギー、単独問題の研究リポジトリを含む。後二検索は該当リポジトリ0件。指定の CONTENTS.md は開き、additive bases、representation function、Erdős–Turán をページ内検索した。[候補リポジトリ](https://github.com/vibemathing/problem-um-opg-150-the-additive-basis-conjecture-fd7bd728)・[指定目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)
* 指定の二つのローカルフォルダの計算・レビューを参照した。etfinite の既存記録は上限6の完全列挙と上限7の部分列挙、上限8で被覆端824の証人を報告している。今回の独立な UNSAT 再現には数え入れない。

* Tang–Chen の原文では十分大きな法 m に対し巡回群上の上界 768 を確認した。[Tang–Chen](https://www.impan.pl/shop/en/publication/transaction/download/product/87680)

## 取得できなかったもの・未確認の範囲

Left to Solve のトップと実在する他問題の URL 形式を確認し、Erdős 28 の個別ページ、一覧検索、API を試したが、ウェブ取得ではアクセス不能、ローカルの curl でも名前解決不能だった。個別ページの進捗は未確認。GitHub の非公開コードや索引にない結果まで含む網羅性は主張しない。指定除外ドメインへの取得は行っていない。[対象ページ](https://lefttosolve.com/p/Erdos28.erdos_28)・[Left to Solve](https://lefttosolve.com/)
