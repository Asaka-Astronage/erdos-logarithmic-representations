# Binary carries, short differences and finite controls

The [three deductions](identities.md) give the exact decomposition of ordered two-sums over digit-carry patterns, an analytic bound using Jensen's formula and Parseval, and a multiscale estimate for short differences of an asymptotic basis with eventual ordered representation bound $K$. For $M=\lfloor\sqrt N\rfloor$, the mean multiplicity over positive differences below $M$ is $\Omega_K(\log N)$. The digit identity and multiscale estimate received a separate line-by-line check. The analytic bound is a working deduction. All three lack a separate ChatGPT review, Lean formalization or individual A/B/C grade. The short-difference argument extends the classical multiscale counting method of Erdős (reported by Stöhr, 1955). These results leave the Erdős–Turán conjecture open. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)

**A finite counterexample to a linear close-pair bound.** For an odd prime $p$, let $S=\{2pi+(i^2\bmod p):0\le i<p\}$, $M=1+\max S$, and $A=S+3MS$. If two unordered pairs of $S$ have the same sum, division by $2p$ recovers the sum of the indices. Reduction modulo $p$ recovers the sum of their squares, hence their product and their unordered pair. Thus $S$ is Sidon. In $A+A$, the high and low sums are uniquely separated and their ordered multiplicities multiply, giving maximum 4. Set $H=2M$. Then $\max A<H^2$, and each of the $p$ disjoint copies of $S$ supplies $\binom{p}{2}$ positive pairs with distance below $H$. Distinct copies are farther apart than $H$. Since $M\asymp p^2$, the total is of order $H^{3/2}$. The finite construction uses the classical Erdős–Turán Sidon set. It has no infinite coverage hypothesis.

**Analytic caution.** Bounded coefficients of an error series $E(z)$ do not give a bound uniform in $r$ for $E(-r)$ as $r\uparrow1$. For instance $E(z)=\sum_{j\ge0} z^{2j}$ has bounded nonnegative coefficients and $E(-r)=(1-r^2)^{-1}$. A proof using such a uniform bound requires an additional cancellation hypothesis.

The first two checks need only the Python standard library. The greedy experiment requires NumPy for the generator and writes a small JSON file in the current directory. The three following scripts compare carry patterns, offsets and moments of that finite example. They supply numerical controls only.

~~~sh
python3 -B et_checks.py
python3 -B close_pairs.py
python3 -B greedy_basis.py 32768
python3 -B test1_carry.py
python3 -B test1b_offsets.py
python3 -B test3_moments.py
~~~
