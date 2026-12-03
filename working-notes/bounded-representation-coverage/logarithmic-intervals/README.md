# Uniform holes at ordered cap seven

Under the global ordered cap seven, the fraction of holes through every sufficiently large endpoint is at least $e^{-40204}/10000$. The two-row rational certificate reproduces the constants. An earlier missing-sums inequality already gives a qualitative positive fraction. The contribution here is the explicit constant. The separate question of approaching lower density one as the cap increases is Erdős problem 749.

[Manuscript](PAPER.md) · [Proof](PROOF.md)

**Verification.** The principal result summarized here was covered by a joint internal ChatGPT high review of five claim groups. Other propositions are author drafts unless explicitly identified in the review scope. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed.

[Earlier qualitative inequality, §12](../../missing-sums/FULL_REPORT.md) · [Hesse](https://github.com/azxer-gif/erdos-turan-lower-bound-8) · [Bhalla on upper density](https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view)

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -B certificate.py
python3 -B finite.py
python3 -B packets.py
~~~
