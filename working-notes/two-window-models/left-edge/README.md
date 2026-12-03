# Many prescribed targets with mass near the left edge

With order $\sqrt L$ high points at the left edge, the smallest set of incompatible first-window demands can exceed $L^{1/170}$. The increase of at most $4k$ in each positive difference multiplicity applies to the particular $|X|\le 2k$ solution. The proof includes a counterexample for arbitrary admissible low sets. The persistent two-pair conclusion additionally assumes the saturation profile $A(Nx)/\sqrt N\to(4/\sqrt\pi)\sqrt{x}$ along scales and an eventual ordered cap of 9. Existence of such scales under that cap alone is open.

[Manuscript and proofs](PAPER.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the scope stated above. No individual A/B/C rating or Lean formalization is recorded. The accompanying finite calculations were rerun. The auxiliary bands calculation was rerun without an archived output for comparison.

The paper builds on the following earlier methods. Priority for the specific result is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Nathanson on finite and infinite bases](https://arxiv.org/abs/math/0302155)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B balanced.py
python3 -B bands.py
python3 -B check.py
python3 -B cuts.py
python3 -B extension.py
~~~
