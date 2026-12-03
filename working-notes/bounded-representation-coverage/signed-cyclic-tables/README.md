# Positive and negative layers of a common Sidon table

Two positive and two negative translates on two complementary colour classes of the same Ruzsa table leave a cyclic hole fraction of at least $1/512-O(p^{-1/16})$. In the integer-window version a fixed global representation cap allows independent thinning. For the separate upper-density theorem a fixed number of signed layers of a common table with a common unit multiplier has a positive deficit below $1/\pi$. The constants are model-specific.

[Manuscript](PAPER.md) · [Proof](PROOF.md) · [Signed](SIGNED.md)

**Verification.** The main claim under the hypotheses above passed internal ChatGPT mathematical review. The finite programs were rerun from the public sources. No Lean proof or individual A/B/C grade is recorded for these results. The paper also gives the open scope of the general Erdős–Turán and density questions.

Priority for the specific extensions is unconfirmed. [Unsigned comparison](../mixed-cyclic-tables/README.md) · [Three-layer obstruction](../three-signed-layers/README.md)

## Reproduction

From this directory, use Python 3.10 or later.

~~~sh
python3 -B finite.py
python3 -B signed_checks.py
python3 -B words.py
~~~
