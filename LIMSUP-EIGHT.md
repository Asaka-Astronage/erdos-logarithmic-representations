# Eight ordered representations in every asymptotic basis of order two

Let $A\subseteq\mathbb N_0$, and suppose every sufficiently large integer is a sum of two elements of $A$. For every $N$ there is an $n\ge N$ with
$$
r_A(n)=|\{(a,b)\in A^2:a+b=n\}|\ge 8 .
$$
Swapping two distinct summands gives two representations. A diagonal pair counts once. This is a lower bound for the Erdős–Turán conjecture, which asks whether $r_A$ is unbounded.

> **Priority (added 30 November 2026).** Jana Hesse's manuscript *On representation counts of asymptotic additive bases of order two* ([GitHub `azxer-gif/erdos-turan-lower-bound-8`](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61), first commit 29 November 2026, 02:44 UTC, with Lean sources) states this theorem as Theorem 1.1(1), with the same counting convention and finitely many exceptions allowed. It appeared one day before the proof here, which was found and formalized without knowledge of that manuscript. The result on this page is therefore an independent proof and an independent Lean formalization of Hesse's theorem, not a new theorem.

[English manuscript (LaTeX)](LIMSUP-EIGHT.tex) · [Lean sources, certificate and exact checkers](et-limsup-eight.zip) · [Related residue-class results allowing missing sums](RESIDUE-LOWER-BOUNDS.md)

## Prior work

Konstantoulas (2013, Theorem 1) gives six infinitely often, including for asymptotic bases. Borwein, Choi and Chu (2006, Theorem 1.1) give a supremum of at least eight under positivity of every square coefficient. The introductions of Li–Chen (2017) and Ding–Zhao (2023) attribute the asymptotic infinitely-often statement to that paper. The stated hypotheses and conclusion in the cited theorem leave an additional implication to establish. Li–Zhang give eight infinitely often under a further Abel-density condition. Hesse (29 November 2026, Theorem 1.1(1)) proves the statement under eventual coverage, also with Abel means and a rational certificate. This manuscript gives a separate direct proof, with different Gram constraints and a degree-32 certificate. Human expert review is pending. [Konstantoulas](https://doi.org/10.4064/aa159-4-1) · [Borwein–Choi–Chu](https://doi.org/10.1090/S0025-5718-05-01777-1) · [Li–Chen](https://doi.org/10.1017/S0004972717000302) · [Ding–Zhao](https://arxiv.org/abs/2307.12311v6) · [Li–Zhang](https://arxiv.org/abs/2605.30922v1) · [Hesse](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61)

## Proof and reproduction

At the paper-review stage on 30 November 2026, Lean formalization was still incomplete. Three implementations checked the finite rational dual certificate. ChatGPT and Claude Opus also independently reviewed the analytic reduction on paper and concluded that it was valid. ChatGPT checked all 578 leading principal minors of the 66 shifted matrices with integer Bareiss elimination. Claude Opus independently reconstructed the dual expression and obtained the same strict contradiction using exact rational arithmetic.

By 12:53 JST that day, the independent rebuild and kernel replay covered the entire theorem, including the analytic step. The Lean entry point is `ET8.arbitrarily_large_eight` in `lean/ET8.lean`. The proof constructs second and fourth moment kernels, bounds a normalized moment assuming an eventual cap of seven, and excludes that bound with a rational certificate. All 79 Lean modules were rebuilt and replayed with `leanchecker` in a separate build. The main theorem uses `propext`, `Classical.choice`, and `Quot.sound`. The finite obstruction is checked inside the Lean kernel. The archive contains the rational and integer checkers. The third checker can be downloaded separately and run against the same certificate. [Claude Opus’s rational checker](check_limsup8_opus.py)

With Elan and Python 3 installed, save the ZIP and the third checker in the same writable directory and run the following.

~~~sh
unzip et-limsup-eight.zip
cd et-limsup-eight
python3 -B analysis/check_analytic.py analysis/analytic32.json
python3 -B analysis/check_integer.py analysis/analytic32.json
python3 -B ../check_limsup8_opus.py analysis/analytic32.json
python3 -B analysis/model_check.py
lake exe cache get
sh check.sh --fresh
~~~

The project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The SHA-256 of the ZIP is `ce825c537b6c21562d84fcd7de74fd9e30fa8cc75f13e14a384ba0f0807646e7`. The SHA-256 of `analysis/analytic32.json` is `35f2ea50661490f5196f58142ef9c936c89fdc92f44ecf79a84a82c7bcbb05d1`.
