# Three-sum coverage by curves over finite fields

Let $V=\mathbb F_p^3$ and let $R_j(A;v)$ count ordered $j$-tuples from $A$ with sum $v$, allowing repetitions. The question is whether one can find, for arbitrarily large primes, a set $A$ of size at most $Kp$ with $R_3(A;v)\le K$ everywhere, at most $K$ points on each affine plane, and at most $Cp^{3-\eta}$ missed sums, with fixed $K,C,\eta>0$. The existence of such a family is open. The notes below concern three obstacles or reductions for particular approaches. [Earlier obstruction for weighted moment curves](../../ORDER-THREE-CURVES.md) · [Conditional transfer for higher orders](../../ORDER-H.md)

## From almost covering to covering

Keep $A$ itself and take its union with $s$ independent uniform translates $A+t_i$, where $s>3/\eta$. A target missed by the triple sum of this union must be missed by every $3A+t_i$, since $A+A+(A+t_i)$ is available. The expected number of such targets is at most $p^3(Cp^{-\eta})^s<1$ for sufficiently large $p$. Some choice covers the whole space. The size and plane bounds grow by a factor at most $s+1$. Summing the ordered representations over all choices of a translate for each summand gives the pointwise bound $(s+1)^3K$. This is the pointwise form of Cinna Davis’s translation argument for critical energy. Also $\sum_v R_3(A;v)^2\le K|A|^3$. The general square-mean question asks for less than uniform representation counts. [Davis, Vector transfers, §1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1192-square-mean-bases/VECTOR-TRANSFERS.md) · [Erdős problem 1192](https://www.erdosproblems.com/1192)

## When the covering maps have independent monodromy

Group the three summands by curve labels. Use one ordered source for each unordered multiset of labels and include all types that can contribute to coverage. Suppose that, off a common lower-dimensional exceptional set, each dominant map is a finite étale cover with transitive geometric monodromy on a fibre of size at least two. Suppose the compositum of their Galois closures is regular over the prime field and its group is the **full product** of these monodromy groups. Assume a bounded number of covers of bounded complexity, including the branch loci, so the normalized finite-field Chebotarev error is uniformly $O(p^{-1/2})$. Images of any discarded non-dominant types must also have bounded complexity and size $O(p^2)$.

For the $i$th action let $d_i$ be its proportion of derangements. In degree $n_i\ge2$, one has $d_i\ge1/n_i$. To see this, let $F$ count fixed points of a uniform group element. Orbit counting on points gives $\mathbb EF=1$, so $\mathbb E(F-1)_+=d_i$. Orbit counting on ordered distinct pairs gives $\mathbb E[F(F-1)]\ge1$. Since $F(F-1)\le n_i(F-1)_+$, the claimed bound follows. A target outside the branch and exceptional sets has a rational lift precisely when its Frobenius fixes a sheet. Thus the missed proportion is $\prod_i d_i+O(p^{-1/2})$. Bounded degrees give a positive lower bound independent of $p$. A subdirect product can project onto every factor while having no simultaneous derangement. For a nonregular cover one must use the actual Frobenius coset. No full-product or regularity check is asserted for arbitrary curves. The earlier weighted-family argument has its own explicit group calculation. [Weighted-family proof](../../ORDER-THREE-CURVES.md)

There are no simultaneous derangements for the natural three-letter and two-letter sign actions of $S_3$. In $S_6$ the standard six-point action and the exceptional six-point action have exactly 90 simultaneous derangements, all of cycle type $(4,2)$. One exact enumeration constructs the six one-factorizations of the complete graph on six vertices. A second uses the cosets of $\mathrm{PGL}_2(5)$. [Enumeration](s6.py) · [Independent group and convolution calculation](fft_check.py)

## Why a quasi-finite birational sum cannot use three nonplanar rational curves

Work over an algebraic closure of characteristic $p$. Let three integral nonplanar rational curves in affine three-space have degree less than $p$. If their coloured addition map were birational and quasi-finite, restrict each curve to an open subset with a birational parameter $t_i$, an open subset of the affine line. The product map is still quasi-finite and birational. By Zariski’s main theorem it is an open immersion into the normal target. Its Jacobian determinant $J=\det(\gamma'_1,\gamma'_2,\gamma'_3)$ is consequently a unit everywhere on this product.

The coordinate ring is a localization of the polynomial ring in $t_1,t_2,t_3$ at univariate factors. Its units factor as $c\prod_i u_i(t_i)$. Divide each derivative column by its corresponding unit, obtaining vector functions $b_i$ with constant nonzero determinant. The values of each $b_i$ span three-space. Otherwise a nonzero linear functional $L$ annihilates the derivative of $L\gamma_i$. On the normalized projective curve this rational function has degree at most the curve degree (its poles are bounded by the hyperplane at infinity). A nonconstant function with zero derivative in characteristic $p$ has degree at least $p$. A constant $L\gamma_i$ would place the curve in a plane.

Since the values of $b_2$ and of $b_3$ span the space independently, their exterior products span its second exterior power. Subtract the determinant identities at any two values of $t_1$. Their difference pairs to zero against all these exterior products, so $b_1$ is constant, contradicting the spanning property. This excludes a quasi-finite birational algebraic map under the stated hypotheses. Generic birationality alone, exceptional fibres and bijectivity only on the rational points fall outside the argument. [Stacks Project, Zariski’s Main Theorem](https://stacks.math.columbia.edu/tag/02LQ)

## Finite experiments

| Configuration | Prime | Observed missed proportion | Product of per-type missed proportions |
|---|---:|---:|---:|
| Binary, three parabolas with coefficients 1, 2, 35 | 101 | 0 | 0.014719 |
| Binary, coefficients 1, 3, 7 | 101 | 0.009803 | 0.014719 |
| Ternary, moment curve with scalar weights 1, 2, 3 | 101 | 0.007474 | 0.008894 |
| Same ternary configuration | 211 | 0.010507 | 0.009463 |
| Ternary, weights 1, 2, 3, 5 | 211 | 0.000067 | 0.000019 |

The product column is a diagnostic for independent coverage by different types. The sign of the ternary deviation changes between 101 and 211 for the same three weights. For the binary calibration the union covers all 10,201 points with maximum ordered count 16.

Four fixed affine images of the moment curve at $p=163,199,251$ missed respectively 90, 176 and 363 vectors with seed 1, and 86, 170 and 322 with seed 2. An independently seeded FFT calculation missed 4, 22 and 102 at $p=61,101,163$. In a separate coloured experiment, each of three curves has three degree-at-most-three polynomial coordinates with zero constant term. Across 300 trials **per prime**, the largest covered fractions for $p=11,13,17,19,23$ were respectively 0.6724, 0.6659, 0.6532, 0.6504 and 0.6454. These are finite observations. They establish no limiting density or asymptotic obstruction for the sampled families.

Run the following commands from this directory with a C11 compiler, Python 3 and NumPy. The direct sum counts and plane counts deduplicate the affine union. The independent calculation rounds FFT convolutions to integers. The coloured experiment counts parameter tuples with one summand of each colour. To reproduce all stored finite tables, run `python3 -B replay.py`. [Reference values](counts.json) · [Replay](replay.py)

~~~sh
cc -std=c11 -O3 link.c -o link
./link 2 101 1 2 35
cc -std=c11 -O3 union.c -o union
./union 4 1 163 199 251
cc -std=c11 -O3 colored.c -o colored
./colored 11 3 300
python3 -B s6.py
python3 -B fft_check.py
~~~

**Verification.** This is a grade-C research note in the publication index. The translate argument and its exponents were checked on paper. A second Claude implementation reproduced the binary calibration and the group obstruction, and tested separate random matrices for the ternary experiment. The geometric arguments are written proofs with the hypotheses above. They have no separate ChatGPT review or Lean formalization. No order-three integer basis with the target bounds is constructed here.
