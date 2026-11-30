# A thin additive basis with sublogarithmic representation counts

There is a set of positive integers whose sumset contains every sufficiently
large integer and whose number of ordered representations of each such integer
is at most $C\log n/\log\log n$. The set can simultaneously have at most
$c\sqrt n$ elements up to $n$. The constants are independent of $n$.

[Challenge.lean](Challenge.lean) states five results. The first three give the
pointwise upper bound, the zero limit after division by $\log n$, and the
same-witness thinness assertion. The last two negate the proposed logarithmic
lower bounds in Erdős (1989), (2) and (10). In Lean, `∃ᶠ n in atTop` means “for arbitrarily large natural numbers”,
and `∀ᶠ n in atTop` means “for all sufficiently large natural numbers”.
The formula `(A + A)ᶜ.Finite` expresses eventual coverage. The proof leaves
open whether representation counts must be unbounded.

## From the construction to the statement

- The finite-field building block uses three parabolas. Their two-fold sums
  cover the plane with bounded multiplicity. The finite-field ingredient
  has precedents in Chen and Tang. The choice of prefix-dependent vertical
  translations bounds the maximum number of mixed representations involving
  the union of all earlier blocks. [Parabolas](Parabolas.lean) · [Finite stage](FiniteStage.lean)
- Encoding the blocks as integers and combining the stages gives the positive
  basis and the eventual pointwise bound. Geometric growth of the scales bounds
  the number of elements up to each cutoff for the same witness.
  [Integer stages](IntegerStage.lean) · [Union and count](TheoremL.lean) · [Thinness](Thin.lean)
- The proof counts possible first summands. The lemma `LogBound.r_eq_orderedPairs`
  identifies that count with the cardinality of the filtered Mathlib
  antidiagonal. This equality connects the construction to the audited
  definition `ErdosLog.r`. Swapping unequal summands gives a second ordered
  pair, and an equal pair contributes once. [Solution](Solution.lean)

## Reproduction

Use the pinned toolchain and manifest. In this directory run

```sh
lake exe cache get
lake build
lake env lean Solution.lean
```

The default build includes all 30 modules carried over from the published
development, including the ancillary three-summand files. Only the five
order-two declarations in the Comparator configuration are submitted for
comparison. The two counting functions have concrete bodies in both
interfaces and are checked through the theorem types. The list of definition
holes is empty. [Comparator configuration](comparator.json)

The local Comparator run used the toolchain's Lean, NanoDa and con-ron
checkers. For a Linux run with bubblewrap, use the starter script's temporary
configuration, which adds the bundled checkers to a copy of the submitted
configuration. The repository-level workflow supplied with this project runs
the complete protected preflight on the selected GitHub commit.
[Starter script](https://github.com/PalomarRegistry/PalomarTemplate/blob/2891de4c48955af824969a263d31b25e7a9a1406/scripts/verify-comparator.sh) · [Build and axioms](VERIFY.log) · [Local comparison](COMPARATOR.log)

The formalization metadata records the prior work, AI contributions and
outstanding human expert review. [Metadata](formalization.yaml)
