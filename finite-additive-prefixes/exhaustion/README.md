# Exact endpoints for two finite representation bounds

Require every integer from 0 through N to occur as an ordered sum of two elements of A in [0,N], counting a diagonal once. For caps 1 through 6 the **last feasible endpoints**, in order, are 0, 5, 12, 55, 69, 323 when the cap applies only through N, and 0, 4, 10, 45, 59, 272 when the cap applies to every sum. The proof table uses the *first infeasible* endpoint for its L column. At cap 6, two enumeration programs agreed on the 116 extremal sets in the interval version. The global node totals reproduce Borwein–Choi–Chu. At cap 7, see the [later polynomial-prefix computations](../../working-notes/polynomial-prefixes/RESULT.md).

[Two explicit global-cap witnesses](examples.json) cover all integers through 824 at cap 8 and 964 at cap 9. These are lower bounds. [Prior literature and original calculation](REPORT.md) · [Exact recorded results](results.json) · [Independent checks](regress.py)

Run python3 -B regress.py from this folder to check every saved witness, independently enumerate the small cases, and compare both cap-six result tables. It does not rerun the entire large cap-six search. The two search implementations are search.cpp and bitsearch.cpp. These are finite computational results, grade C in scope. ChatGPT review and Lean verification of the exact endpoints are unrecorded.

For the all-sum caps two through five, the endpoints 4, 10, 45 and 59 were already reported by Grekos, Haddad, Helou and Pihko (2003), §6.5. The independent SAT/LRAT reconstruction is linked from the corrected comparison. [Known endpoints and certificates](../scale-limited-integer-sums/nonnegative/README.md)
