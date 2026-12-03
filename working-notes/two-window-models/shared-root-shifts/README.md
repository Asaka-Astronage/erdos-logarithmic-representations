# The spacing of two shifts with a shared root

With a uniform bound on ordered sums and positive difference multiplicities, two designated shifts sharing one high root across $\alpha N$ distinct four-representation targets need $\Omega(\sqrt N)$ distinct spacings. An infinite integer set attains this order along a sequence of scales, with at most 8 ordered representations for every sum and at most 801 occurrences of each positive difference. The construction has gaps in its sumset. The unrestricted integer recipients in the same-pair transfer lemma need not already have four representations.

[Manuscript](PAPER.md) · [Proof](PROOF.md) · [Integer construction](MODEL.md) · [Quadratic relation](NONLINEAR.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the hypotheses above. No individual A/B/C grade or Lean formalization is recorded. Four programs reproduced the saved outputs. A separate recount checked all ordered sums, positive differences and shifts of the chosen roots at primes 137 and 257. In the former 291-point block there were 16 marked targets and 14 distinct spacings. The infinite-stage upper bounds use the proof.

The transfer arguments use earlier additive-combinatorial constructions and counting lemmas. Priority for the specific results is unconfirmed. [Bourgain and Chang on nonlinear configurations](https://arxiv.org/abs/1608.05448) · [Previous two-shift obstruction](../seven-curvatures/TWO_SHIFTS.md)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B directions.py
python3 -B model.py
python3 -B quadratic.py
python3 -B transfer.py
~~~
