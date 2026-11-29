# 三項の有限群基底についての先行確認

加数の反復を許し、同じ集合からちょうど三つ選ぶ順序付き表現を対象とした。確認した原論文のうち、有限群の薄い基底の定理は被覆とサイズを与える。点ごとの表現数まで一様に抑える有限体・巡回群の定理で確認できたものは二項を扱う。今回の三条件を同時に与える既知の定理は、この検索では特定できなかった。

| 照合した原論文 | 今回との関係 |
|---|---|
| G. Kozma・A. Lev, *Bases and decomposition numbers of finite groups* (1992) | 冒頭の基底は二項積で、最小化する量は集合の濃度。個々の元の表現数を制御する命題ではない。[著者公開版](https://www.wisdom.weizmann.ac.il/~gadyk/site/lev1.pdf) |
| Y. Yang, *Rohrbach’s Conjecture for Finite Groups* (2026年11月のプレプリント) | 任意の有限群・任意の固定次数で薄い基底を与えると主張する。重み付き定式化は異なる集合の積の被覆と各集合の濃度上界。三集合を合併したときの同一成分からの三項表現数は結論に含まれない。[原稿と定理の記述](https://arxiv.org/abs/2611.16938) |
| I. Z. Ruzsa, *A just basis* (1990) と L. Haddad・C. Helou, *Additive bases representations in groups* (2008) | 二項版の局所構成が該当する。後者では奇標数有限体の二次元積で上界 18、奇標数の有限体の加法群でも絶対上界を与える。そこで定義される表現集合は順序対。巡回群の Ruzsa 数も二項の量である。[Ruzsa](https://doi.org/10.1007/BF01302934)・[Haddad–Helou §§1–2](https://math.colgate.edu/~integers/a5cant2005/a5cant2005.pdf)・[Li–Chen p. 381](https://doi.org/10.1017/S0004972717000302) |
| S. Konyagin・V. Lev, *The Erdős–Turán problem in infinite groups* | 系1は巡回群と素数指数群も含み、二項表現数に群と独立な上界を与える。三次元の群に二項版を使うと、被覆に必要な集合のサイズは少なくとも群位数の平方根になる。[原論文](https://arxiv.org/abs/0901.1649) |
| *An explicit economical additive basis* | 有限局所入力は補題2.2の二項の法平方構成。高次の Erdős–Tetali 型結果への言及から有限三項の点別定数上界は得られない。[原論文の補題2.2](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/an-explicit-economical-additive-basis/F749896F8A541F7CF51238D198C9B064) |
| *Sidon basis in polynomial rings over finite fields* | 三項被覆を調べているが、Sidon 性が一意性を課すのは二項和であり、群も多項式環の加法群である。[原論文](https://arxiv.org/abs/1510.07000) |

サイズと点別上界の差は本問の群でも直接確かめられる。三つの座標軸の和集合は高々 $3p$ 点で全域を三項被覆する。原点だけで、第一軸上の最初の二点を自由に選び、第三点を負の和に取って $p^2$ 個の順序付き表現を持つ。

[障害定理の範囲と証明](ORDER-THREE-CURVES.md)
