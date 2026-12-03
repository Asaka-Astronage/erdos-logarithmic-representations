# Holes in three signed Ruzsa layers

For two positive translates on one colour class of a Ruzsa table and a reflected translate on the complementary colour, at least $1/32-O(p^{-1/8})$ of the cyclic residues are holes. In the integer model the layers can be thinned independently under the fixed global ordered cap. At $p=13$ the two-colour search has minimum six holes. With three independently chosen layers all 156 residues can be covered with peak 22. [Finite counterexample](finite-counterexample.py)

[Manuscript](PAPER.md) · [Proof](PROOF.md)

**Verification.** The main claim under the hypotheses above passed internal ChatGPT mathematical review. The finite programs were rerun from the public sources. No Lean proof or individual A/B/C grade is recorded for these results. The paper also gives the open scope of the general Erdős–Turán and density questions.

Priority for the specific extensions is unconfirmed. [Previous transfer from cyclic covers](../doubling-windows/TRANSFER.md) · [Ruzsa’s cyclic construction](https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf#page=10)

## Reproduction

From this directory, use Python 3.10 or later. Install Kissat for the finite SAT check.

~~~sh
python3 -B balance.py
python3 -B centre_sat.py
python3 -B characters.py
python3 -B charts.py
python3 -B cyclic.py
python3 -B finite-counterexample.py
python3 -B finite.py
~~~
