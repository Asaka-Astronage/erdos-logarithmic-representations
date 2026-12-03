# Restricted models for simultaneous saturation in two windows

Write $I_1=[L,2L)$, $I_2=[2L,4L)$ and let $U_A(n)$ count **unordered pairs of distinct elements** of $A$ with sum $n$. The windows grow with $L$. In the fixed-start question, the start $n_*$ of the cap $U_A(n)\le4$ is independent of $L$. Saturation requires both a vanishing exceptional proportion outside levels 1 and 4 and a mean tending to 2 in each window. The earlier moving-start counterexample allows the cap to begin at $L$. [Earlier counterexample](../two-window-counterexample/README.md)

| Model | What the proof gives |
|---|---|
| [Arithmetic progression as the low part](progression/PROOF.md) | With a fixed square-root point budget and the cap from $L$, the exceptional targets in the two windows plus the second-window targets with at least three high–high pairs number at least $c_K L$. The low part must be a single progression. |
| [High points encoded as edge sums](edge-sums/PROOF.md) | At a scale satisfying the two-kernel saturation law, at least $1-\sqrt{3\pi}/4-o(1)$ of the high points lie outside any single translate of the distinct two-sums of a $B_4$ set. The law is an additional hypothesis. |
| [Four-pair targets for a prescribed high set](four-pair-targets/OVERVIEW.md) | A construction from Singer difference sets forces at least $7/8-o(1)$ of the first window to stay uncovered if all its designated four-pair targets in the second window are preserved. A different three-digit construction permits a first-window cover while violating the first-window cap. |

**Verification.** All three papers passed an internal ChatGPT review with these restrictions. The finite examples have executable checks. The prefix calculation also has a separate integer-array implementation. No Lean formalization or individual A/B/C rating was recorded. The second result supplies outlying points. An implication sending those points to a particular four-pair target of the third result remains open. The general fixed-start question and the Erdős–Turán conjecture remain open.

The edge-sum count uses the difference estimate of Erdős and Turán and Cilleruelo's quasi-Sidon argument. The prescribed high sets build on Singer difference sets and earlier generalized Sidon constructions. Priority for the new model-specific conclusions is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Cilleruelo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf) · [Martin and O'Bryant](https://arxiv.org/abs/math/0408081)

From this directory run the standard-library scripts with Python 3.10 or later. The last six replay the examples and the [exact prefix table](four-pair-targets/prefix-enumeration.md).

~~~sh
python3 -B progression/check.py
python3 -B progression/joint.py
python3 -B edge-sums/check.py
python3 -B edge-sums/packing.py
python3 -B edge-sums/switch.py
python3 -B four-pair-targets/controls.py
python3 -B four-pair-targets/finite.py
python3 -B four-pair-targets/small_extensions.py
python3 -B four-pair-targets/shadow.py
python3 -B four-pair-targets/check_prefix.py
python3 -B four-pair-targets/pair_test.py
~~~

## Further reviewed results

- [How many targets can a common low set satisfy?](local-targets/README.md). For certain fixed high sets, arbitrary levels 1 or 4 on any $k$ targets can be met by a low set obeying the global cap 4. No common low set covers the entire first window under the second-window cap. Along a sequence, $k$ can grow as $\lfloor L^{1/900}\rfloor$. The first-window sparse portion has relative denominator $|J|$, not $L$.
- [Many prescribed targets with mass near the left edge](left-edge/README.md). With order $\sqrt L$ high points at the left edge, the smallest set of incompatible first-window demands can exceed $L^{1/170}$. The increase of at most $4k$ in each positive difference multiplicity applies to the particular $|X|\le 2k$ solution. The proof includes a counterexample for arbitrary admissible low sets. The persistent two-pair conclusion additionally assumes the saturation profile $A(Nx)/\sqrt N\to(4/\sqrt\pi)\sqrt{x}$ along scales and an eventual ordered cap of 9. Existence of such scales under that cap alone is open.
- [Five minimal demands forcing a fifth pair](five-targets/README.md). A fixed finite high set admits five first-window demands such that every proper subcollection has a common capped cover, but all five force a fifth pair at a second-window target already having two high–high pairs. At a genuine saturation scale a translation by at least a fixed positive multiple of the scale sending all candidates into one row is excluded under the stated hypotheses. Other possible mechanisms remain open.
- [Independent selection at nearby targets](independent-selection/README.md). Under the stated left-edge mass, bounded high–high representation count and sparse demand-difference hypotheses, a bounded number of distinct nearby first-window demands can be met while keeping every second-window row with at most two high–high pairs at level 4 or below. Two mixed pairs may fill both spare places. The result excludes a forced fifth pair. Equation (6) is an additional sufficient condition.
- [Feasible quadruples and the seven-curvature example](seven-curvatures/README.md). An infinite sparse set has global ordered representation count at most 8 and positive difference multiplicities at most 99. Along a sequence of cuts, its four-representation targets can fail the preceding sufficient collision test on a positive proportion, while still having quadratically many feasible alternative quadruples in the scale parameter. The set has arbitrarily large gaps and is not an asymptotic basis. The corresponding claim for bases remains open.

## Two shifts with common high endpoints

- [The spacing of two shifts with a shared root](shared-root-shifts/README.md). With a uniform bound on ordered sums and positive difference multiplicities, two designated shifts sharing one high root across $\alpha N$ distinct four-representation targets need $\Omega(\sqrt N)$ distinct spacings. An infinite integer set attains this order along a sequence of scales, with at most 8 ordered representations for every sum and at most 801 occurrences of each positive difference. The construction has gaps in its sumset. The unrestricted integer recipients in the same-pair transfer lemma need not already have four representations.
- [Simultaneous transfer under a Costas relation](costas-transfer/README.md). Under condition (A), the stated Costas relation and a uniform bound on the multiplicity of the first shift among donors, the number of **ordered recipient–donor pairs** passing both designated rows is $\gg N^2$. Recipients and donors already have four representations. The constant depends on the initial donor density as well as the stated bounds. In a separate trace model, fixing the entire trace table and the first multiplier leaves at most two second multipliers. Whether these hypotheses occur with positive density in a genuine asymptotic basis remains open.

## Four-pair uniqueness and saturation

- [Uniqueness at the four-pair level](level-four-uniqueness/README.md). In a single infinite integer set with at most eight ordered representations everywhere, a positive proportion of genuine four-representation targets have $\gg N^2$ root tuples consistent with every row through three pairs. Only the original tuple also passes the four-pair rows. The deletion estimate applies to each fixed spurious root under the specified budget. The construction has gaps between scales.
- [Saturation windows and a quotient construction](saturation-and-quotients/README.md). One infinite set with at most eight ordered representations covers macroscopic windows at infinitely many scales. None of the true four-representation targets in these windows has the two-shift branch (A). The gaps between windows are unbounded. For bases without a prescribed cap, universal saturation is equivalent to the Erdős–Turán conjecture. The unrestricted equivalence follows already from low-digit replication. The quotient also preserves zero mass at every fixed difference under the stated hypothesis. The fixed-cap-nine basis question remains open.
