# Uniqueness at the four-pair level

In a single infinite integer set with at most eight ordered representations everywhere, a positive proportion of genuine four-representation targets have $\gg N^2$ root tuples consistent with every row through three pairs. Only the original tuple also passes the four-pair rows. The deletion estimate applies to each fixed spurious root under the specified budget. The construction has gaps between scales.

[Manuscript](PAPER.md) · [Basis](BASIS.md) · [Marks](MARKS.md) · [Proof](PROOF.md)

**Verification.** The stated main results passed internal ChatGPT mathematical review. No individual A/B/C rating or Lean formalization is recorded for these new claims. We reran the supplied finite calculations. Priority for the specific conclusions is unconfirmed.

[Earlier transfer theorem](../costas-transfer/TRANSFER.md) · [Earlier four-pair construction](../four-pair-targets/PROOF.md)

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -B geometry.py
python3 -B integer_check.py
python3 -B mark_checks.py
python3 -B prefix_window.py
python3 -B product_levels.py
python3 -B integer_check.py --shared 1 --targets 2
python3 -B integer_check.py --shared 2 --targets 2
~~~
