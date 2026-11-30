# Eight ordered representations in every asymptotic basis of order two

Let $A\subseteq\mathbb N_0$, and suppose every sufficiently large integer is a sum of two elements of $A$. For every $N$ there is an $n\ge N$ with
$$
r_A(n)=|\{(a,b)\in A^2:a+b=n\}|\ge 8 .
$$
Swapping two distinct summands gives two representations. A diagonal pair counts once. This is a lower bound for the Erdős–Turán conjecture, which asks whether $r_A$ is unbounded.

[English manuscript (LaTeX)](LIMSUP-EIGHT.tex) · [Lean sources, certificate and exact checkers](et-limsup-eight.zip) · [Related residue-class results allowing missing sums](RESIDUE-LOWER-BOUNDS.md)

## Prior work

Konstantoulas (2013, Theorem 1) gives six infinitely often, including for asymptotic bases. Borwein, Choi and Chu (2006, Theorem 1.1) give a supremum of at least eight under positivity of every square coefficient. Later introductions, including Li–Chen and Ding–Zhao, attribute the asymptotic infinitely-often statement to that paper. The stated hypotheses and conclusion in the cited theorem leave an additional implication to establish. Li–Zhang give eight infinitely often under a further Abel-density condition. This manuscript supplies a direct proof from eventual coverage. Priority is uncertain, and human expert review is pending. [Konstantoulas](https://doi.org/10.4064/aa159-4-1) · [Borwein–Choi–Chu](https://doi.org/10.1090/S0025-5718-05-01777-1) · [Li–Chen](https://doi.org/10.1017/S0004972717000302) · [Ding–Zhao](https://arxiv.org/abs/2307.12311v6) · [Li–Zhang](https://arxiv.org/abs/2605.30922v1)

## Proof and reproduction

The Lean entry point is `ET8.arbitrarily_large_eight` in `lean/ET8.lean`. The proof constructs second and fourth moment kernels, bounds a normalized moment assuming an eventual cap of seven, and excludes that bound with a rational certificate. All 79 Lean modules were rebuilt and replayed with `leanchecker` in a separate build. The main theorem uses `propext`, `Classical.choice`, and `Quot.sound`. The finite obstruction is checked inside the Lean kernel. Two Python checkers independently check the rational matrix certificate used in the manuscript.

With Elan and Python 3 installed, run the following in a writable directory.

~~~sh
unzip et-limsup-eight.zip
cd et-limsup-eight
python3 -B analysis/check_analytic.py analysis/analytic32.json
python3 -B analysis/check_integer.py analysis/analytic32.json
python3 -B analysis/model_check.py
lake exe cache get
sh check.sh --fresh
~~~

The project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The SHA-256 of the ZIP is `ce825c537b6c21562d84fcd7de74fd9e30fa8cc75f13e14a384ba0f0807646e7`. The SHA-256 of `analysis/analytic32.json` is `35f2ea50661490f5196f58142ef9c936c89fdc92f44ecf79a84a82c7bcbb05d1`.
