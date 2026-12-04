# Shared splits for binary additive bases

A bound on the number of occupied binary input positions lets one remove the highest output bit from a family of targets using a common set of cuts. Two disjoint translates of a finite trace double its ordered representation count. Iterating gives a qualitative proof of Nešetřil and Serra’s Theorem 1 for binary, order-two bases. The paper also gives an integer split condition sufficient for $R(A)\ge 2^{\lceil k/2\rceil}$. Its hypotheses have not been derived for arbitrary asymptotic bases. [Proof and finite tables](proof.md) · [Original paper](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/115/3/83685/the-erdos-8211-turan-property-for-a-class-of-bases) · [Earlier Ramsey-free digit-layer argument](../short-carry-layers/PROOF.md)

For $Q=2^j$, inequality (2) applies to lower powers $t<2^{j-f(2)}$. For a different, explicitly specified target set $E_j$, the thin shell basis in (5) requires exactly $\lfloor j/4\rfloor-9$ cuts whenever $j\ge40$. Its representation function is unbounded. This identifies a limitation of using only thinness and asymptotic coverage. At $Q=128$, the cap-6 and cap-8 finite sets require three and two cuts respectively for the seven lower powers, although both have maximum shortest carry length seven.

Grade C, alternative proof of a known theorem and rigorous finite computations. An independent AI mathematical review followed the descent and shell construction, accepted the stated qualifications and reproduced the finite cut numbers by separate enumeration. No separate ChatGPT review or Lean formalization is recorded for this version. The numerical FFT on the shells is a supplementary check. The infinite coverage assertion uses the CRT proof.

Run `python3 -B finite_splits.py` for the finite cases. Run `python3 -B independent.py` with NumPy for a second enumeration and a shell convolution below $2^{27}$, which uses several GB of memory. Passing 24 in place of the default 27 gives a smaller numerical check. [Finite data](bases.py) · [Integer results](finite_splits-results.txt) · [Independent results](independent-results.txt)

[Global ordered caps with short binary carries, the fixed-weight density estimate and shared split lists](../global-cap-carries/README.md). The finite table bounds ordered representations through twice the coverage endpoint. The density estimate applies to a fixed binary weight.

[Piercing and packing common integer cuts, with corrected finite witnesses and small-cap maxima](interval-packing/README.md).
