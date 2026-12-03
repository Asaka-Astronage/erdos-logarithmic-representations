# Independent selection at nearby targets

Under the stated left-edge mass, bounded high–high representation count and sparse demand-difference hypotheses, a bounded number of distinct nearby first-window demands can be met while keeping every second-window row with at most two high–high pairs at level 4 or below. Two mixed pairs may fill both spare places. The result excludes a forced fifth pair. Equation (6) is an additional sufficient condition.

[Manuscript and proofs](PAPER.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the scope stated above. No individual A/B/C rating or Lean formalization is recorded. The accompanying finite calculations were rerun. The asymptotic conclusions rely on the written proofs.

The paper builds on the following earlier methods. Priority for the specific result is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Sándor](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf) · [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B check.py
python3 -B diffuse.py
python3 -B joint.py
python3 -B profiles.py
python3 -B roots.py
~~~
