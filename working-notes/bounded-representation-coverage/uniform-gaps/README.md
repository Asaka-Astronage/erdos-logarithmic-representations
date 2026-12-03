# Decomposable sets and fully covered windows

If $A=B+D$ with both factors of size at least two and global ordered cap seven, then $\liminf A(x)/\sqrt{x}=0$ and $A+A+[0,w]$ has lower density zero for every fixed nonnegative integer $w$. In a separate construction of fixed depth $h$, the reciprocal sum of starts of fully covered doubling windows grows as $(\log\log X)^h$ up to constants depending on $h$. The proof for infinite Sidon sequences is published separately.

[Manuscript](PAPER.md) · [Direct](DIRECT.md) · [Proof](PROOF.md) · [Sidon proof](https://github.com/Asaka-Astronage/sidon-sumset-density/blob/main/PROOF.md)

**Verification.** The principal result summarized here was covered by a joint internal ChatGPT high review of five claim groups. Other propositions are author drafts unless explicitly identified in the review scope. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed. In the proof of Theorem 2, the ratio of products at the largest differing index is at least the stated ratio. The older window upper bound 240 is superseded by 68.

[Prior harmonic-sum construction](../../coverage-and-digits/BOUNDED_DEPTH_HARMONIC.md) · [Sidon sumset density](https://github.com/Asaka-Astronage/sidon-sumset-density) · [Improved window bound](../doubling-windows/README.md)

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -B boxes.py
python3 -B direct.py
python3 -B finite.py
python3 -B packets.py
python3 -B trees.py
~~~

The infinite Sidon lower bound also follows from Cilleruelo and Nathanson’s 2006 perfect difference set and Erdős–Freud equidistribution. Its novelty claim has been withdrawn. The $31/240$ bound has been verified in Lean. [Priority correction and formalization](https://github.com/Asaka-Astronage/sidon-sumset-density)
