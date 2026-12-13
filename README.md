# An additive basis with sublogarithmic representation counts

[Triple convolution energy, finite covers and representation bounds](order-three-rows/energy-and-coverage/README.md)

This Lean-verified result concerns Paul Erdős’s 1989 logarithmic representation conjecture, equation (2). It constructs a single set $S$ of positive integers such that every sufficiently large integer is a sum of two elements of $S$, and the number of ordered representations (with the diagonal counted once) satisfies

$$
r_{S,S}(n)\le C\frac{\log n}{\log\log n}
$$

for every sufficiently large $n$. In particular, $r_{S,S}(n)/\log n\to0$, giving a counterexample to the logarithmic conjecture. The written construction can also be chosen with an unbounded representation function. The Erdős–Turán conjecture on unboundedness for all additive bases remains open. [Erdős, *Some Old and New Problems on Additive and Combinatorial Number Theory*, p. 181, equation (2)](https://combinatorica.hu/~p_erdos/1989-33.pdf)

The construction uses finite-field blocks from three parabolas, which provide coverage at each stage. An affine projection and the choice of the remaining rows control representations involving the entire union of earlier stages. The same set has a bounded average for a suitable exponential function of $r(n)\log(2+r(n))$. [Written proof in Japanese](LOG_BOUND.md) · [Lower bound for peaks between successive stages](INTEGER-PEAKS.md)

## Translation and incidence on one finite plane

At prime 397 the certified mixed-representation peak falls from 312 to 307 for the same prior stages and row count. A Lean file proves the single-plane incidence and displacement statements. [Finite computations, paper and Lean](mixed-plane-incidence/README.md)

## English manuscript

The English manuscript follows the Lean construction. It includes the same-witness thin-basis corollary, which adds $\lvert S\cap[1,x]\rvert=O(\sqrt x)$ to eventual coverage and the pointwise bound. The resulting witness also contradicts the thin-basis assertions in Erdős’s 1989 paper, p. 182, equations (10) and (11). The 1989 logarithmic conjecture on p. 181 is the main attribution. The result also answers Erdős’s 1956 existence question for order two. [Manuscript (PDF)](THEOREM-L.pdf) · [LaTeX source](THEOREM-L.tex) · [Manuscript-to-Lean map](PAPER-LEAN-MAP.md) · [Thin-basis theorem](Thin.lean) · [1956 question](https://www.renyi.hu/~p_erdos/1956-17.pdf#page=6)

The twelve-page manuscript also proves a minimal-basis corollary on paper. Its December 9 revision details authorship and the scope of the Lean and ChatGPT checks. [Revised manuscript and verification](papers/thin-minimal-basis/README.md) · [Hexagon public preprint, v1](https://hexagonmath.org/abs/2612.00888v1)

## Prior work

Erdős proved an $O(\log n)$ upper bound. Ruzsa constructed a basis with bounded quadratic mean. Tang and Chen used three parabolas in finite groups. Tang used that construction to strengthen the quantitative square-mean result. The draft adapts Tang's finite-field construction and controls the maximum contribution of all earlier stages together. Sárközy and Sós gave a different construction with two representations outside $O(x^{\log_4 3})$ exceptions up to $x$. Here the upper bound applies at every sufficiently large $n$. [Erdős 1954](https://combinatorica.hu/~p_erdos/1954-04.pdf) · [Ruzsa](https://doi.org/10.1007/BF01302934) · [Tang and Chen](https://doi.org/10.4064/cm104-1-6) · [Tang](https://doi.org/10.1017/S0004972708000075) · [Sárközy–Sós, Lemma 4.1](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=11)

The finite-field stage is not new. Tang (2010, Lemma 2.3) already uses this family of three parabolas for $p\ge11$, with at most 16 representations of each sum, and attributes the sum bound to Chen (2008, Lemma 2). Yueer Yang (Zenodo, 8 September 2026, Lemma 3.1) uses exactly the same coefficients, with at most 18 ordered representations, together with random invertible affine maps, a digit transfer to the integers and geometric gluing of stages. That basis satisfies $\sum_{n\le X}r(n)^4=O(X)$ but has $\max_{n\le X}r(n)\asymp X^{1/4}$. The new ingredient here is the prefix-dependent vertical shifts, which control the maximum of the mixed representation counts against all earlier stages at once and yield the pointwise bound. We have not found an earlier proof of a pointwise $o(\log n)$ bound for an asymptotic basis of order two. Kuang and Wang (2026) obtain $O(\log\log n)$ on a set of density one, without eventual coverage. [Tang 2010, Lemma 2.3](https://doi.org/10.1017/S0004972710000353) · [Chen 2008](https://doi.org/10.1016/j.jnt.2008.03.005) · [Yang 2026, §§3–6](https://zenodo.org/records/22667324)

Táfula’s Conjecture 1.6 proposes a logarithmic lower bound for every asymptotic basis, including the unweighted binary case. His Theorem 1.5 proves that a particular independent-inclusion random model has infinitely many missing values below the logarithmic threshold. In the present construction, finite-field blocks guarantee coverage, and the choice of blocks controls representations between stages. [Táfula, §1.3, Theorem 1.5 and Conjecture 1.6](https://arxiv.org/html/2405.01530v3#S1.SS3)

## Verification and reproduction

[`LogBound.theorem_L_positive`](TheoremL.lean) proves the positive-integer pointwise bound and eventual coverage for a single set. [`LogBound.ratio_tendsto_zero`](Corollary.lean) proves the limit explicitly. Claude wrote a separate Lean statement of the conjecture’s negation using an independent count on ordered pairs and proved it from the limit corollary. The Lean files use `propext`, `Classical.choice`, and `Quot.sound`. The verification script rebuilds from source and independently checks the exported proof terms with `leanchecker`. The exponential-average bound and the lower bound for peaks are presented in the written notes. [Formalization and scope](FORMALIZATION.md) · [Direct negation of the logarithmic conjecture](StrongNeg.lean)

Codex produced the pointwise proof and formalization. Claude independently rederived the written argument, rebuilt the main Lean theorem, checked the exported proof terms and formalized the limit corollary. A separate ChatGPT review checked the theorem statement against the mathematical formulation. Human expert review is pending.

With Elan installed, run:

```sh
lake update
lake exe cache get
lake env sh verify-lean.sh
```

The finite models count representations of the actual integer sets, including cross-stage sums. With Python 3 and NumPy installed, run `python3 -B audit_model.py | cmp - model-results.json`. The reduced models check the construction mechanics at small dimensions. [Finite model details](MODEL.md) · [Saved exact counts](model-results.json)

## Three-sum coverage in finite fields

For curves in a three-dimensional vector space over a prime field, a note gives a conditional obstruction from Frobenius derangements, a Jacobian obstruction for three rational curves, and finite experiments comparing binary and ternary sums. [Proofs, hypotheses and reproducible counts](working-notes/three-sum-coverage/README.md)

## Deletion and repair of a Theorem L basis

A working note selects a witness $S$ for Theorem L with the following property. Every subset $A\subseteq S$ with $r_A(n)=o(\log n/\log\log n)$ satisfies $\liminf_{x\to\infty}|A\cap[0,x]|/\sqrt{x}=0$. Any asymptotic basis that improves the bound must therefore use at least $(\sqrt 2-o(1))\sqrt x$ points outside this $S$ along an unbounded sequence of scales. A separate conditional repair lemma gives an $O(1)$ increase in the representation bound when a thin set has uniformly bounded local counts on square-root-length intervals and at most $O(x^{1/2-\delta})$ missing sums up to $x$. The notes give written proofs and reproducible finite checks. Human expert review and Lean formalization of these new statements are pending. [Deletion obstruction](DELETION-BARRIER.md) · [Conditional repair lemma](DELETION-ABSORPTION.md) · [Finite experiments](DELETION-EXPERIMENTS.md) · [Related work](DELETION-REFERENCES.md)

## Eight ordered representations infinitely often

For every asymptotic additive basis of order two, arbitrarily large integers have at least eight ordered representations. Lean verifies the whole argument, including the finite rational obstruction. Several later papers attribute this statement to Borwein, Choi and Chu, whose Theorem 1.1 assumes full coverage and gives a supremum bound. Jana Hesse proved the same theorem one day earlier, with Lean sources (Theorem 1.1(1), [GitHub](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61), 29 November 2026). The proof and formalization here are independent of that manuscript and do not claim priority. Expert review is pending. The Erdős–Turán conjecture asks for unbounded counts and remains open. [Theorem, manuscript and Lean reproduction](LIMSUP-EIGHT.md)

## Residue classes and a lower bound of eight

Lean proofs show that the ordered representation count is at least eight infinitely often under residue-class sparsity hypotheses. The upper density of uncovered targets can be less than $5/54$ modulo 3 or less than $1/64$ modulo 4. A separate modulo 4 theorem permits a positive counting ratio when the uncovered targets have density zero. Hesse's Theorem 1.1 gives eight infinitely often for every asymptotic basis, and in part (2) under an Abel-density condition on missing sums, so these conditional results are largely subsumed. [Statements, proofs, and reproduction](RESIDUE-LOWER-BOUNDS.md)

## Pairwise local relaxation for binary representations

There are compatible singleton and pair moments for every positive target with ordered representation counts between one and four in each target's local distribution. Exact enumeration of the corresponding integer prefixes gives eight at target 55 and zero at target 56. [Working proof, rational data, and replay](pairwise-local-relaxation/README.md)

## Three-point local relaxation with cap three

Sharing all moments of order at most three, with representation cap three and coverage from $M$, the local relaxation first becomes infeasible at target 16, 20, 24 and 25 for $M=4$, $5$, $6$–$9$ and $10$. In each case this is exactly where integer prefixes die out. Exact integer cubic certificates are checked over every Boolean configuration of every row. Starts $M=11$–$14$ remain undetermined. [Results, certificates and checker](three-point-local-relaxation/README.md)

## Finite additive prefixes

Explicit finite sets cover all integers from zero through 522, 1,616 and 4,355 under global ordered representation caps of 8, 10 and 12 respectively. [Witnesses, exact verification, and related work](finite-additive-prefixes/README.md)

## Convex sequences and missing sums

A separate working note treats integer sequences with eventually nondecreasing gaps. If $a_k=(\pi/8)k^2+o(k^{4/3})$, the sumset misses $\gg X^{2/3}$ integers up to every sufficiently large $X$. An eventually convex asymptotic basis must have equal consecutive gaps at a lower density of at least $0.0964$ among its indices. These are written proofs with finite checks and related work. [Convex sequences and missing sums](CONVEX-GAPS.md)

## Four representations with distinct summands

For each $h\ge3$, every asymptotic basis of order $h$ gives four different $h$-element representations for arbitrarily large targets, even after excluding any finite set of summands. This gives $4h!$ ordered representations infinitely often. The stronger conclusion is proved in a written note. [Proof and prior work](HIGHER-ORDER-FOUR-REPRESENTATIONS.md)

## Lower bounds for higher-order bases

For every asymptotic basis of order $h\ge3$, Lean verifies an explicit threshold attained at arbitrarily large targets by the ordered representation count. This threshold is 24 for order three and 96 for order four. [Statement, proof, prior work and Lean sources](HIGHER-ORDER-LOWER-BOUNDS.md)

## Higher-order sums

For each fixed $h\ge3$ and $0<\varepsilon<1$, a separate working note gives a set $A$ of positive integers for which $hA$ has lower natural density at least $1-\varepsilon$ and every sufficiently large $n$ has $O_{h,\varepsilon}(\log n/\log\log n)$ ordered $h$-term representations. A second construction gives natural density one and $O_h(\log n/\sqrt{\log\log n})$. The note also gives a conditional reduction for eventual coverage. Lean checks the conditional three-term assembly and selected finite lemmas. [Working proof](ORDER-H.md) · [Experiments and Lean scope](ORDER-H-EXPERIMENTS.md) · [Related work](ORDER-H-REFERENCES.md)

### Obstructions to three-term coverage over finite fields

A fixed number of scalar-weighted and translated cubic moment curves cannot provide both full three-term coverage in $\mathbb F_p^3$ and a representation bound uniform in $p$. This includes sums mixing different curves, and allows the weights and translations to vary with $p$. A separate argument gives a growing peak for the inverse curve from a cubic field extension. The general arguments are in the written proof. Lean checks the algebraic identities, a zero-sum lower bound and a concrete coverage failure. [Proof and scope](ORDER-THREE-CURVES.md) · [Computational reproduction](ORDER-THREE-CURVES-CHECK.md) · [Related work](ORDER-THREE-CURVES-REFERENCES.md)

Licensed under the [Apache License 2.0](LICENSE).

## Interval witnesses and automatic bases

[Finite prefix lower bounds with explicit points](finite-additive-prefixes/interval-cap/) · [Automatic bases and Albayrak’s prior result](automatic-bases/) · [Even-target identity and cap two](even-targets/)

[Working manuscripts, proofs, certificates, prior work and verification status](WORKING-NOTES.md)

The [level-eight density formalization](working-notes/level-eight-density/lean/Density.lean) is an independent Lean proof. Priority for the unconditional infinitely-often threshold eight belongs to Hesse. The positive lower-density consequence for bounded representation functions also follows from Hesse’s method. The additional conditional level-eight and level-24 estimates are in the [density manuscript](working-notes/representation-density/FULL_REPORT.md). [Hesse, original proof](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61)

[Counterexample to the moving-start two-window inequality, with an independent checker](working-notes/two-window-counterexample/README.md)

[Two-window model theorems for arithmetic progressions, edge sums and prescribed four-pair targets](working-notes/two-window-models/README.md)

[Finite all-sum witnesses through 11,526 at cap 14 and 77,833 at cap 18](finite-additive-prefixes/interval-cap/README.md)

[Five reviewed two-window results](working-notes/two-window-models/README.md#further-reviewed-results) · [Prefixes with bounded carry runs](finite-additive-prefixes/binary-carries/README.md) · [Carry identities, short differences and finite controls](working-notes/short-difference-models/README.md)

[Sharp spacing for two shifts sharing a root and simultaneous Costas transfer](working-notes/two-window-models/README.md#two-shifts-with-common-high-endpoints)

[Four-pair uniqueness and saturation](working-notes/two-window-models/README.md#four-pair-uniqueness-and-saturation) · [Bounded representation, holes and doubling windows](working-notes/bounded-representation-coverage/README.md) · [Scale-limited integer sums](finite-additive-prefixes/scale-limited-integer-sums/README.md) · [Infinite Sidon sumset density](https://github.com/Asaka-Astronage/sidon-sumset-density)

[Minimal thin asymptotic basis from Theorem L](working-notes/minimal-thin-basis/README.md) · [Signed cyclic tables and density](working-notes/bounded-representation-coverage/README.md#signed-cyclic-tables-and-density) · [Finite prefixes and fractional weights](finite-additive-prefixes/scale-limited-integer-sums/nonnegative/README.md) · [Two-target polynomial controls](working-notes/two-kernel-controls/README.md)

[Thin minimal basis paper](papers/thin-minimal-basis/README.md) · [Short carries on digit layers](finite-additive-prefixes/binary-carries/short-carry-layers/README.md) · [Known finite endpoints and independent LRAT proofs](finite-additive-prefixes/scale-limited-integer-sums/nonnegative/sat-certificates/README.md) · [Polynomial-calculus degree and local moment relaxations](working-notes/proof-degree-and-local-moments/README.md) · [Gaps and analytic moment corrections](working-notes/gaps-and-higher-moments/README.md) · [Cap-16 witness through 29,805](finite-additive-prefixes/interval-cap/README.md)

[Shared cuts and a binary proof of the Nešetřil–Serra theorem](finite-additive-prefixes/binary-carries/shared-splits/README.md) · [Uniqueness certificates for the four known extremal prefixes](finite-additive-prefixes/scale-limited-integer-sums/nonnegative/sat-certificates/README.md)

[Global ordered caps with short binary carries, the fixed-weight density estimate and shared split lists](finite-additive-prefixes/binary-carries/global-cap-carries/README.md). The finite table bounds ordered representations through twice the coverage endpoint. The density estimate applies to a fixed binary weight.

[Piercing and packing common integer cuts, with corrected finite witnesses and small-cap maxima](finite-additive-prefixes/binary-carries/shared-splits/interval-packing/README.md).

[Abel mean and variance of ordered self-representations, with a corrected all-scale bound](working-notes/abel-variance/README.md).

[Finite even-target witnesses through 150](even-targets/finite-prefixes/README.md) include a corrected cardinality and two direct ordered-pair counts.

[Exact holes in seeded square-root samples](finite-additive-prefixes/seeded-square-root/README.md). Two independent counts for 40 finite sets, with corrected coverage and dyadic peak estimates (grade C).

## Order-three rows, integer transfers and counterexamples

The individual constructions, proofs, corrections and reproduction commands are indexed in the [order-three row collection](order-three-rows/README.md).

[Five-plane proof of Theorem L, with a weighted exponential estimate and finite-stage companion proofs](working-notes/five-plane-basis/README.md)
