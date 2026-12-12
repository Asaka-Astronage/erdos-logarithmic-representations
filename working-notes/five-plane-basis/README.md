# A five-plane proof of the logarithmic representation bound

There is a set $S$ of positive integers with $S(x)\asymp\sqrt{x}$ for which every sufficiently large integer is a sum of two members of $S$. Let $r(n)$ count ordered representations, including a diagonal pair once. The construction uses five finite-field planes per stage. For some $c>0$ it gives

$$
\sum_{n\le x}\exp\!\left(c\left[r(n)\log(1+r(n))+
\sum_{a+b=n,\ a,b\in S}\log\frac{n}{\min(a,b)}\right]\right)\ll x .
$$

Consequently $r(n)\ll \log n/\log\log n$ pointwise. The first part of the proof controls old points in affine subspaces using the earlier stages' own representation bounds. The final random table then controls the weighted count. The appendix gives the finite basis and its lift to the integers. The allowable weight in the exponential estimate was corrected to $\theta=\beta\log(4)/12$. [Complete five-plane proof and construction, in Japanese](FiveProof.md) · [Exponent arithmetic](check.py)

## Companion proofs

- A seven-plane calculation gives the weighted stage estimate with the corrected parameter. Other derivations bound intersections for all translates, the last random table and small summands. [Seven planes](seven-plane-weighted.ja.md) · [All translates](all-translates.ja.md) · [Last row](last-row.ja.md) · [Small summands](small-summands.ja.md)
- Two notes examine the peaks of independent tables and a separate construction in growing dimension. The latter obtains a positive finite limit superior for $\log r(n)/\sqrt{\log n}$ on its own basis. [Independent-table peaks](random-peaks.ja.md) · [Growing dimension](growing-dimension.ja.md)
- For arbitrary old point sets of size $1\le w\le Q=p^d$ in a finite stage, fixed $d\ge12$ and sufficiently large $p$, the worst-case optimum over the allowed tables and changes of coordinates is of order $1+\log p/(\log\log p+\log(Q/w))$. The lower bound uses a worst-case old set. Whether such a set can occur along the actual construction remains open. [Finite minimax proof](arbitrary-old-points.ja.md) · [Prefix groups](prefix-groups.ja.md)

## Prior work and verification

The existing Theorem L already gives the logarithmic pointwise order. The five-plane proof uses restrictions satisfied by the actual earlier stages and supplies a weighted exponential estimate. The general Erdős–Turán bounded-representation question and the minimum possible dimension remain open here. Background includes Ruzsa's quadratic-mean construction and the finite-field parabolas of Tang and Chen. [Earlier theorem and historical references](../../README.md) · [Earlier finite-stage proof](../../LOG_BOUND.md) · [Ruzsa](https://doi.org/10.1007/BF01302934) · [Tang–Chen](https://doi.org/10.4064/cm104-1-6)

**Verification.** Grade B working proofs. A separate Codex reviewer accepted the corrected five-plane argument conditional on the stated construction. The seven-plane correction and the translates, last-row, small-summand, independent-table and growing-dimension arguments were checked in separate reviews. The prefix-group and arbitrary-old-set notes were reviewed by the coordinating researcher. No separate ChatGPT or journal referee report is recorded. Lean sources elsewhere in this repository verify the earlier logarithmic theorem. The five-plane proof, the weighted estimate and the finite minimax statement are hand proofs. Priority of these refinements remains unverified.

Run `python3 check.py` in this directory to reproduce the projection and weight exponents with exact rational arithmetic. This check covers the exponent comparisons in the five-plane proof.
