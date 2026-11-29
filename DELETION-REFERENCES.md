# 二項加法基底の削除・修理に関する関連文献

- Erdős–Nathanson は、所定個数の削除と外部点の追加で二項基底性が戻る例を構成した。定理 6 は追加表現数の一様上限を課していない。また、別の論文の補題 1 と定理 1 では、特定の目標に一対を残す削除を使いながら二項和集合を保存する。 [Oscillations of bases, 定理 6](https://www.renyi.hu/~p_erdos/1975-29.pdf#page=5) · [Additive bases with many representations](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-74.pdf)
- Chen の偶奇二進桁基底では、$X=4^m$ 未満の各成分の自己和は高々 $3^m$ 種。各 $n\le2X$ の順序付き表現数を $K$ 以下にした部分集合は、どちらの成分にも $\sqrt{K3^m}$ 個までしか残せない。$K=X^{o(1)}$ なら、平方根規模の外部点が必要になる。今回の障害定理では、母集合自身がすでに $O(\log n/\log\log n)$ の点ごとの上界を持ち、二段から正の割合を残した場合に同じ次数のピークが生じる。 [Chen, 定理 1 の証明](https://doi.org/10.1016/j.crma.2012.10.022)
- Nešetřil–Serra は二進支持に制約のある漸近基底の表現数が非有界になる定理を示した。別稿の系 4.3 の具体的な母集合では、すべての元の第 $\ell$ ビットが 0 なので、二つの元の和は $-1\bmod 2^{\ell+1}$ を覆わない。その母集合の中に二項漸近基底は存在しない。 [原論文、定理 1・3](https://www.impan.pl/shop/publication/transaction/download/product/83685) · [著者稿、系 4.3 の直後](https://iti.mff.cuni.cz/series/2008/409.pdf#page=7)
- Kuang–Wang の定理 1.4 は密度 1 の整数上で $O(\log\log n)$ の評価を与える。修理の十分条件では、例外の個数を $O(x^{1/2-\delta})$ に収める仮定に加え、局所点数も制御する。 [Kuang–Wang, 定理 1.4 と §3](https://arxiv.org/html/2607.16613v1)

照合した範囲では、今回の障害定理や修理命題と仮定・結論が一致する公刊定理は確認できなかった。優先権は未確定で、専門家による査読はまだ行われていない。
