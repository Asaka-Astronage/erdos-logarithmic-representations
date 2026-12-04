# Finite prefixes with bounded binary carry runs

Let $N_s(K)$ be the last endpoint $N$ for which a set $A\subseteq[0,N]$ represents every integer through $N$ in at most $K$ ordered ways and at least once by a pair whose binary addition has no more than $s$ consecutive outgoing carries. Diagonals count once. All pairs contribute to the cap.

| $K$ | $s=0$ | $s=1$ | $s=2$ | $s=3$ | $s=4$ | unrestricted |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 3 | 5 | 5 | 5 | 5 |
| 3 | 7 | 11 | 12 | 12 | 12 | 12 |
| 4 | 15 | 27 | 35 | 55 | 55 | 55 |
| 5 | 32 | 41 | 59 | 64 | 69 | 69 |

Python 3 and the Kissat executable on PATH reproduce all 24 parameter combinations and the [witnesses](witnesses.txt). The program scans successive $N$ and directly checks the cap and the existence of an eligible pair for each target of every satisfying assignment. UNSAT for the next endpoint gives the upper value in the solver computation. Truncation preserves the conditions, since summands are nonnegative. No independently checked UNSAT certificate, ChatGPT review, Lean proof or separate A/B/C grade is recorded. Unrestricted endpoints agree with the known values. Nešetřil and Serra study restrictions on binary support for infinite bases. Fixed carry length controls the contribution per run. The table supplies no uniform bound for an arbitrary basis. [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685) · [Grekos et al.](https://www.impan.pl/shop/en/publication/transaction/download/product/82265)

~~~sh
python3 -B carry_prefix.py 2,3,4,5 0,1,2,3,4,inf
~~~

A separate greedy set covers the first 16,384 positive targets with 439 points. Its peak ordered multiplicity is 20 on the prefix. The minimum carry-run length among representations is tabulated by the target’s binary digit sum. Run `python3 -B carry_greedy.py 16384`. [Histogram](carry_greedy-results.txt)

[Fixed-weight layers, short-carry representations and the Nešetřil–Serra comparison](short-carry-layers/README.md)

[Shared cuts and a binary proof of the Nešetřil–Serra theorem](shared-splits/README.md) · [Uniqueness certificates for the four known extremal prefixes](../scale-limited-integer-sums/nonnegative/sat-certificates/README.md)

[Global ordered caps with short binary carries, the fixed-weight density estimate and shared split lists](global-cap-carries/README.md). The finite table bounds ordered representations through twice the coverage endpoint. The density estimate applies to a fixed binary weight.
