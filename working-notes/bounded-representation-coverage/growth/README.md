# Square-root growth and odd representation caps

For $B_2[g]$ sequences, positive lower density of the sumset is equivalent to a uniform lower square-root counting bound. At ordered cap four the existence question is Erdős problem 158. An odd cap $2g+1$ with $g\ge1$ can be reduced by one, existentially, while retaining positive lower density up to a factor of three. A different infinite cap-four example has positive upper sumset density, but every cap-three subset has only $O(X^{2/3})$ sums through $X$. The parent in this obstruction has lower density zero.

[Manuscript](PAPER.md)

**Verification.** The principal result summarized here was covered by a joint internal ChatGPT high review of five claim groups. Other propositions are author drafts unless explicitly identified in the review scope. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed. The independent SciPy/HiGHS model reports finite optima for X = 10, 20, 30, 40. Every archived maximizing set was recounted directly for the cap on all sums and its prefix coverage. Optimality at cap two relies on solver status. [Finite witnesses](milp-witnesses.txt)

[Erdős, Sárközy and Sós, Problem 9](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) · [Problem 158](https://www.erdosproblems.com/158) · [Problem 749](https://www.erdosproblems.com/749)

## Reproduction

Run from this directory with Python 3.10 or later. The optional coverage MILP also requires NumPy and SciPy.

~~~sh
python3 -B cover_milp.py
python3 -B finite.py
python3 -B grid.py
~~~
