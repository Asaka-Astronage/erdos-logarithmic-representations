# A thin minimal asymptotic basis with a logarithmic representation bound

A digit modification of the stage construction for Theorem L gives a minimal asymptotic basis of order two with $A(x)=O(\sqrt{x})$ and ordered representation count $r_A(n)=O(\log n/\log\log n)$. Each element is indispensable for infinitely many targets having a unique unordered representation. Whether the original seed contains a minimal subbasis remains open.

[Manuscript](PAPER.md)

**Verification.** Internal ChatGPT mathematical review accepted the argument as a nontrivial corollary of the specific Theorem L construction. The recorded grade is B. The seed has a Lean formalization. The new minimality argument is a paper proof. The finite program was rerun and does not establish the infinite conclusion by itself.

Priority for the specific extensions is unconfirmed. [Theorem L and its construction](../../LOG_BOUND.md) · [Erdős and Nathanson](https://www.renyi.hu/~p_erdos/1979-25.pdf) · [Larsen on the separate robustness properties](https://arxiv.org/abs/2603.03472)

## Reproduction

From this directory, use Python 3.10 or later.

~~~sh
python3 -B verify.py
~~~

The finite example reduced 1,797 available points to an inclusion-minimal cover of a finite prefix with 159 points. The two test windows have 147,744 targets each. [Program output](verify-results.txt)

[English manuscript, §7](../../papers/thin-minimal-basis/main.pdf) · [LaTeX source](../../papers/thin-minimal-basis/main.tex)
