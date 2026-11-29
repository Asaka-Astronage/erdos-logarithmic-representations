# Related work on higher-order representation counts

This note studies positive integers and ordered tuples, with repetition allowed. The literature comparison concerns the cofinite higher-order question. Priority for the density results has not been established. [Scope and proof](ORDER-H.md)

- Erdős–Tetali, *Representations of Integers as the Sum of k Terms* (1990), Theorem 1 は各固定次数で全大整数について下限・上限とも対数オーダー。原文の定義は厳密増加列。順列を許した相異なる項の部分は $h!$ 倍。重複項の上界はこの変換だけでは従わない。[原論文](https://tetali.math.gatech.edu/PUBLIS/et.pdf)
- Vu, *On a refinement of Waring’s problem* は、べき数集合の薄い部分基底を使い、十分大きい項数で対数オーダーを与える。Wooley は必要な項数を改善。いずれも今回の一様上界より大きい。[Vu 原論文](https://doi.org/10.1215/S0012-7094-00-10516-9)・[Wooley 原論文](https://www.math.purdue.edu/~twooley/publ/2003VU.pdf)
- Táfula, *An extension of the Erdős–Tetali theorem*, (1.1) は母関数の $h$ 乗で定義し、順序と重複を含む。主定理で $f(x)=(x\log x)^{1/h}$ とすれば、この規約でも $r_h\asymp\log n$。*Representation functions with prescribed rates of growth* の対数を下回る領域に関する記述は予想・確率的根拠。[拡張定理](https://arxiv.org/abs/1807.10200)・[後続原論文](https://arxiv.org/abs/2405.01530)
- Táfula (2026), §1 は無重みの場合を含む定量予想を明示。論文の Theorem 1.2 は係数の $p$ 進付値が指定された法で相異なることを仮定し、全係数が 1 の場合は適用できない。$h=2$ の初期の対数下界の問いは Erdős 自身にもある。「Erdős–Tetali」は対数オーダーの存在定理の著者名とし、下界の予想の出典は区別した。[Táfula 2026, §1](https://arxiv.org/html/2609.11848v1)・[2024年講演 p.5](https://www.ime.usp.br/~tafula/hndt/prescr_%28Jun24%29.pdf)・[Erdős 1961](https://renyi.hu/~p_erdos/1961-22.pdf)
- #28 は二項基底の表現数の非有界性。#1192 は全大整数を覆う $r$ 次基底で二乗平均有界が可能かを問うもので、Ruzsa の解決は $r=2$。平均と最大は区別を要する。#157 の Pilatte の肯定解は三項で被覆し、二項の重複を制御する。本件は三項の重複自体を問う。[#28](https://www.erdosproblems.com/28)・[#1192](https://www.erdosproblems.com/1192)・[#157](https://www.erdosproblems.com/157)・[Pilatte](https://arxiv.org/abs/2303.09659)
- 有限群の二項基底や、両符号を許す整数群上で任意の表現関数を実現する結果がヒットした。自然数上での高次の点別上界への移行はこれらの結論に含まれない。[Konyagin–Lev](https://arxiv.org/abs/0901.1649)・[Nathanson](https://arxiv.org/abs/math/0302091)

Peter Hegarty’s introduction distinguishes density-one coverage from an asymptotic basis. His prescribed-representation theorems use subsets of the signed integers, where cancellation can fill holes. [*The inverse problem for representation functions for general linear forms*, Integers 8 (2008), A16](https://math.colgate.edu/~integers/i16/i16.pdf)
