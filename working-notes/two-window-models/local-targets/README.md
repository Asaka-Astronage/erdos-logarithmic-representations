# How many targets can a common low set satisfy?

For certain fixed high sets, arbitrary levels 1 or 4 on any $k$ targets can be met by a low set obeying the global cap 4. No common low set covers the entire first window under the second-window cap. Along a sequence, $k$ can grow as $\lfloor L^{1/900}\rfloor$. The first-window sparse portion has relative denominator $|J|$, not $L$.

[Manuscript and proofs](PAPER.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the scope stated above. No individual A/B/C rating or Lean formalization is recorded. The accompanying finite calculations were rerun. The asymptotic conclusions rely on the written proofs.

The paper builds on the following earlier methods. Priority for the specific result is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Nathanson on finite and infinite bases](https://arxiv.org/abs/math/0302155)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B finite.py
python3 -B labels.py
python3 -B patterns.py
python3 -B supports.py
~~~
