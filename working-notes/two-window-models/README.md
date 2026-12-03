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
