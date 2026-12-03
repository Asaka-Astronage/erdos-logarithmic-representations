# Saturation windows and a quotient construction

One infinite set with at most eight ordered representations covers macroscopic windows at infinitely many scales. None of the true four-representation targets in these windows has the two-shift branch (A). The gaps between windows are unbounded. For bases without a prescribed cap, universal saturation is equivalent to the Erdős–Turán conjecture. The unrestricted equivalence follows already from low-digit replication. The quotient also preserves zero mass at every fixed difference under the stated hypothesis. The fixed-cap-nine basis question remains open.

[Manuscript](PAPER.md) · [Proof](PROOF.md) · [Quotient](QUOTIENT.md)

**Verification.** The stated main results passed internal ChatGPT mathematical review. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed.

[Ding, Sun and Zhao, §3](https://arxiv.org/html/2607.06167v1#S3) · [Earlier low-digit transfer](../../fixed-differences/PROOF_TRANSFER.md)

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -B extension.py
python3 -B model.py
python3 -B prefix.py
python3 -B quotient.py
~~~
