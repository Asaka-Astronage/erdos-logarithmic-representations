# Five minimal demands forcing a fifth pair

A fixed finite high set admits five first-window demands such that every proper subcollection has a common capped cover, but all five force a fifth pair at a second-window target already having two high–high pairs. At a genuine saturation scale a translation by at least a fixed positive multiple of the scale sending all candidates into one row is excluded under the stated hypotheses. Other possible mechanisms remain open.

[Manuscript and proofs](PAPER.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the scope stated above. No individual A/B/C rating or Lean formalization is recorded. The accompanying finite calculations were rerun. A separate implementation reproduced the small-cut enumeration through $L=11$.

The paper builds on the following earlier methods. Priority for the specific result is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Sándor](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf) · [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B few_rows.py
python3 -B incidence.py
python3 -B model.py
python3 -B rounding.py
python3 -B translate.py
c++ -O2 -std=c++17 rows.cpp -o rows-check
./rows-check 11
~~~
