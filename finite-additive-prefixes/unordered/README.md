# Finite coverage with unordered sums

For A contained in {0,…,N}, require every integer from 0 to N to be a sum. Count unordered pairs and include the diagonal once. Exhaustion for N=20 gives minimum cap 2. Among the sets attaining this cap the minimum size is 7, with unique minimizer {0,1,3,4,9,11,16}. Omitting the minimum-size condition changes the uniqueness question.

The largest endpoint for cap 2 is 55. A fresh Kissat run returned an explicit witness at 55 and UNSAT at 56. The historical run did not retain a proof trace. The [independent integer-prefix enumeration](../../working-notes/local-moments/16/verify.py) supplies an alternate check for coverage starting at 1. For cap 2 on unordered sums the equivalent ordered ceiling is 4. Every witness in the table was recounted on its entire interval. These finite calculations are grade C in scope. A separate ChatGPT review and Lean proof of these counts are unrecorded. See the [finite-prefix literature](../README.md).

Run python3 s2.py for N=20. With Kissat on PATH, run python3 threshold.py for N=53 through 56. [Point sets](data.json) · [Interactive sum table, downloadable HTML](grid.html).
