# Finite additive prefixes with bounded representations

For each row below, the supplied finite set $A\subseteq\mathbb N_0$ represents every integer from $0$ through $N$ as a sum of two of its elements. The ordered representation count is at most $R$ at **every** nonnegative integer. A diagonal pair counts once. The first missing sum of each displayed set is $N+1$.

| Cap $R$ | Last covered integer $N$ | $|A|$ | $\max A$ |
|---:|---:|---:|---:|
| 8 | 522 | 54 | 504 |
| 10 | 1,616 | 102 | 1,542 |
| 12 | 4,355 | 178 | 4,277 |

These are explicit lower bounds for the best possible prefix lengths. Optimality of the three endpoints and priority for these witnesses are unconfirmed. The computation concerns finite sets. It leaves the Erdős–Turán unboundedness conjecture for infinite bases open.

## Reproduce the checks

The point lists came from a local search. A membership-based check independently confirmed every ordered count through the first missing sum. The included verifier counts all ordered pairs and also checks the cap on sums above the displayed endpoint. [Witness data](witnesses.json) · [Exact verifier](verify.py)

~~~sh
python3 -B verify.py
~~~

## Related work

Borwein, Choi and Chu use a related search over zero–one polynomials. Table 1 gives maximum degrees 264 and 328 for their classes with coefficient caps 6 and 7. Membership in their search class guarantees coverage through the degree of the polynomial. All three point lists here belong to that class for their respective caps because $N\ge\max A$. Table 2 reports lower bounds on the number of terms for larger caps, which is a separate statistic from the endpoint $N$ tabulated here. [Borwein–Choi–Chu, Lemma 2.6 and Tables 1–2](https://www.sfu.ca/~schoia/paper/erdos.pdf)

[Additional witnesses with an interval cap, including their exact global maxima](interval-cap/README.md)

Four additional witnesses also obey the indicated cap on every sum. Their (cap, endpoint) pairs are (12, 4385), (14, 11526), (16, 29805) and (18, 77833). The linked table distinguishes all-sum caps from interval caps. [Exact checks and point sets](interval-cap/README.md)

[Unordered counts, the endpoint 55, and the finite sum table](unordered/README.md)

[Exact endpoints through cap 6, and global-cap examples reaching 824 and 964](exhaustion/README.md)

[Exact small computations with an additional bound on binary carry runs](binary-carries/README.md)

[Scale-limited representations using signed integers](scale-limited-integer-sums/README.md)

[Shared cuts and a binary proof of the Nešetřil–Serra theorem](binary-carries/shared-splits/README.md) · [Uniqueness certificates for the four known extremal prefixes](scale-limited-integer-sums/nonnegative/sat-certificates/README.md)

[Global ordered caps with short binary carries, the fixed-weight density estimate and shared split lists](binary-carries/global-cap-carries/README.md). The finite table bounds ordered representations through twice the coverage endpoint. The density estimate applies to a fixed binary weight.

[Piercing and packing common integer cuts, with corrected finite witnesses and small-cap maxima](binary-carries/shared-splits/interval-packing/README.md).

[Exact holes in seeded square-root samples](seeded-square-root/README.md). Two independent counts for 40 finite sets, with corrected coverage and dyadic peak estimates (grade C).
