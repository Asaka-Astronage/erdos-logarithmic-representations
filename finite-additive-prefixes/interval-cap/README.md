# Finite prefixes with a cap on the covered interval

Let $N(R)$ be the greatest endpoint for which $0\in A\subseteq[0,N]$ represents every $0\le n\le N$ in one to $R$ ordered ways. A diagonal counts once. Every endpoint below is a lower bound. The last column counts the maximum over **all** sums of this particular witness. A value greater than $R$ is permitted beyond the covered interval.

| $R$ | Covered through | Points | Maximum over all sums |
|---:|---:|---:|---:|
| 6 | 300 | 38 | 14 |
| 8 | 600 | 61 | 15 |
| 10 | 1,700 | 114 | 16 |
| 12 | 4,385 | 180 | 12 |
| 14 | 11,268 | 306 | 14 |
| 16 | 29,805 | 527 | 16 |
| 18 | 77,833 | 887 | 18 |

The witnesses for caps 14, 16 and 18 miss 11,269, 29,806 and 77,834 respectively. Earlier witnesses for the same caps remain in the data file.

Grade C finite records. SAT assignments or finite-set searches supplied the points. A direct count checked every covered integer, and a second pair-counting implementation verified the table at publication. Separate ChatGPT review and Lean formalization are unrecorded. There is no upper-bound certificate for these endpoints. Run `python3 verify.py` with assertions enabled. The SAT encoder takes the cap and endpoint as arguments. The prefix counter provides a smaller enumeration check.

For comparison Grekos, Haddad, Helou and Pihko give the values 0, 5, 12, 55 and 69 at caps 1 through 5; Borwein, Choi and Chu's polynomial convention bounds every coefficient, including those beyond the endpoint. Global priority for these numerical lower bounds is unconfirmed. [Grekos et al.](https://www.impan.pl/shop/en/publication/transaction/download/product/82265) · [Borwein et al.](https://www.sfu.ca/~schoia/paper/erdos.pdf) · [Earlier all-sum witnesses](../README.md)

[Exhaustive computation for cap 6 (exact endpoint 323) and stronger global-cap witnesses at 8 and 9](../exhaustion/README.md)
