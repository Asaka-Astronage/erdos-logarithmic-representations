# Upper density for translates of a common cyclic table

With prime base field and one common cyclic mother table and multiplier per cutoff, a fixed number of same-sign translates has a uniform deficit below $1/\pi$. The finite Sidon set may change with the cutoff. In the two-translate Ruzsa case with comparable modulus and cutoff the explicit upper bound is 0.317891632. The note gives the hypotheses for Ruzsa, Bose–Chowla and Singer tables.

[Manuscript](PAPER.md) · [Mixing](MIXING.md) · [Proof](PROOF.md)

**Verification.** The main claim under the hypotheses above passed internal ChatGPT mathematical review. The finite programs were rerun from the public sources. No Lean proof or individual A/B/C grade is recorded for these results. The paper also gives the open scope of the general Erdős–Turán and density questions.

Priority for the specific extensions is unconfirmed. [Single-layer comparison](../anchors-and-single-layers/README.md) · [Singer block construction](../../shell-constructions/SINGER_BLOCKS.md)

## Reproduction

From this directory, use Python 3.10 or later.

~~~sh
python3 -B charts.py
python3 -B checks.py
python3 -B finite.py
~~~
