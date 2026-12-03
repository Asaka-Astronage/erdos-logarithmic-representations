# The least cap for fully covered doubling windows

Let $W$ be the least global ordered cap allowing a single infinite set to cover $[m,2m)$ by sums for infinitely many $m$. Then $4\le W\le68$. Transferring cyclic covers of ordered cap $R$ with $k\ge2$ heights gives cap $kR+4$. Ding, Sun and Zhao supply $R=32$ along unbounded moduli. The resulting cap-68 example covers $[m,3m)$ infinitely often and has sumset lower density zero. The exact value of $W$ is open.

[Manuscript](PAPER.md) · [Curves](CURVES.md) · [Rows](ROWS.md) · [Transfer](TRANSFER.md)

**Verification.** The principal result summarized here was covered by a joint internal ChatGPT high review of five claim groups. Other propositions are author drafts unless explicitly identified in the review scope. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed. The lower estimate uses the weak-Sidon upper-density bound at cap three. The upper estimate uses the cited cyclic theorem.

[Ding, Sun and Zhao, Theorem 1.3](https://arxiv.org/abs/2607.06167) · [Sándor and Yang](https://arxiv.org/abs/1705.03316)

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -B curves.py
python3 -B cyclic.py
python3 -B finite.py
python3 -B opposite.py
~~~
