# Anchors, multiple scales and single-layer Sidon bounds

A block construction rules out a proposed necessity of triples meeting old points, even when the limiting continuous triple integral is positive. There is also a multiscale sum-of-coverage bound for fixed scale count and separated scales. The sharper one-layer bound $15/16-\sqrt7/4$ requires a single fixed infinite Sidon sequence; the affine table, modulus, translation and height may vary with the cutoff. Allowing the Sidon set itself to vary breaks that conclusion.

[Manuscript](PAPER.md) · [Anchors](ANCHORS.md) · [Ruzsa](RUZSA.md) · [Upper](UPPER.md)

**Verification.** The main claim under the hypotheses above passed internal ChatGPT mathematical review. The finite programs were rerun from the public sources. No Lean proof or individual A/B/C grade is recorded for these results. The paper also gives the open scope of the general Erdős–Turán and density questions.

Priority for the specific extensions is unconfirmed. [Erdős–Freud](https://doi.org/10.1016/0022-314X%2891%2990083-N) · [The 2006 construction and its density consequence](https://github.com/Asaka-Astronage/sidon-sumset-density/blob/main/PRIOR.md)

## Reproduction

From this directory, use Python 3.10 or later.

~~~sh
python3 -B anchors.py
python3 -B finite.py
python3 -B lifts.py
python3 -B profiles.py
~~~
