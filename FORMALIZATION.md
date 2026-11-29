# Lean formalization of the pointwise bound

The formalized statement supplies one set of positive integers $S$ and one real constant $C>0$. The sumset $S+S$ contains every sufficiently large natural number. For every sufficiently large $n$, the number of ordered pairs $(a,b)\in S^2$ with $a+b=n$ is at most $C\log n/\log\log n$. The diagonal pair is counted once. `LogBound.r_eq_orderedPairs` identifies the first-summand count used in the proof with the count on the natural-number antidiagonal. The corollary proves that the ratio to $\log n$ tends to zero. [Theorem and counting definition](TheoremL.lean) · [Limit corollary](Corollary.lean)

Claude independently stated the logarithmic conjecture using the finiteness of $(A+A)^c$ and a count defined directly on ordered pairs. `strong_conjecture_false` proves that it is false that every such $A$ has some $c>0$ with $r_A(n)\ge c\log n$ for infinitely many $n$. Its proof connects the independent count to the original count via `LogBound.r_eq_orderedPairs` and applies the limit corollary. [Direct negation](StrongNeg.lean)

The thin-basis module proves that the same set also has at most $c\sqrt n$ elements at most $n$. A second independent formulation gives a direct negation of the 1989 thin-basis assertion (10). [Thin-basis theorem](Thin.lean) · [Direct negation of (10)](Erdos10.lean) · [Manuscript-to-Lean map](PAPER-LEAN-MAP.md)

The proof proceeds through a finite-field stage in $\mathbb F_p^{32}$, a lift to integers, and a sequence of stages whose sum intervals overlap. The formal proof counts exceptional affine projections and vertical-translation tables directly. It chooses the tables in blocks ending at depths 4, 7, 8, 9, 11, 13 and 16. The written proof presents the corresponding estimates using expectations. [Finite stage](FiniteStage.lean) · [Integer stage](IntegerStage.lean) · [Stage sequence](StageSequence.lean) · [Written proof](LOG_BOUND.md)

To reproduce the check from the repository root with Elan installed:

```sh
lake update
lake exe cache get
lake env sh verify-lean.sh
```

The project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The script compiles 29 modules and rechecks the exported proof terms for the pointwise theorem, the limit corollary, the ordered-count identity, both direct negations, and the thin-basis theorem. It also checks the higher-order note’s conditional three-term theorem and selected finite results. The expected kernel output is `Lean default kernel accepts the solution`. The binary theorems use `propext`, `Classical.choice`, and `Quot.sound`. [Verification script](verify-lean.sh)

The extra exponential-average estimate and the lower bound for peaks are documented in the written proofs. The Erdős–Turán conjecture on unbounded representation counts for every asymptotic basis remains open. [Erdős’s logarithmic conjecture, equation (2)](https://combinatorica.hu/~p_erdos/1989-33.pdf) · [Erdős Problems #28](https://www.erdosproblems.com/28)
