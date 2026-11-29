# An additive basis with sublogarithmic representation counts

This is an AI-assisted working proof concerning Paul Erdős’s 1989 logarithmic representation conjecture, equation (2). It constructs a single set $S$ of positive integers such that every sufficiently large integer is a sum of two elements of $S$, and the number of ordered representations (with the diagonal counted once) satisfies

$$
r_{S,S}(n)\le Crac{\log n}{\log\log n}
$$

for every sufficiently large $n$. The construction can be chosen with an unbounded representation function. The Erdős–Turán conjecture on unboundedness for all additive bases remains open. [Erdős, *Some Old and New Problems on Additive and Combinatorial Number Theory*, p. 181, equation (2)](https://combinatorica.hu/~p_erdos/1989-33.pdf)

The construction uses finite-field blocks from three parabolas, which provide coverage at each stage. An affine projection and the choice of the remaining rows control representations involving the entire union of earlier stages. The same set has a bounded average for a suitable exponential function of $r(n)\log(2+r(n))$. [Written proof in Japanese](LOG_BOUND.md) · [Lower bound for peaks between successive stages](INTEGER-PEAKS.md)

## Prior work

Erdős proved an $O(\log n)$ upper bound. Ruzsa constructed a basis with bounded quadratic mean. Tang used three parabolas to strengthen the quantitative square-mean result. The draft adapts Tang's finite-field construction and controls the maximum contribution of all earlier stages together. Sárközy and Sós gave a different construction with two representations outside $O(x^{\log_4 3})$ exceptions up to $x$. Here the upper bound applies at every sufficiently large $n$. [Erdős 1954](https://combinatorica.hu/~p_erdos/1954-04.pdf) · [Ruzsa](https://doi.org/10.1007/BF01302934) · [Tang](https://doi.org/10.1017/S0004972708000075) · [Sárközy–Sós, Lemma 4.1](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=11)

## Verification and reproduction

Codex produced the proof. A separate Codex verification rederived the argument and ran independent small models. A separate ChatGPT review examined the proof and prior work. External mathematical review is pending. Lean covers auxiliary lemmas about intersections with lines, finite exponential moments, and digit overflow. The affine projection estimate, the integer transfer, and the construction of the infinite set are proved in the manuscript.

With Elan installed, run:

```sh
lake update
lake exe cache get
lake env lean LogBoundCore.lean
```

The finite models count representations of the actual integer sets, including cross-stage sums. With Python 3 and NumPy installed, run `python3 -B audit_model.py | cmp - model-results.json`. The reduced models check the construction mechanics at small dimensions. [Lean source](LogBoundCore.lean) · [Finite model details](MODEL.md) · [Saved exact counts](model-results.json)
