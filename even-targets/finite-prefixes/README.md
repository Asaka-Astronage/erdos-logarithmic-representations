# Even targets on finite prefixes

For a set $A\subseteq\{0,\ldots,N\}$, count ordered pairs with $r_A(t)=\#\{(a,b)\in A^2:a+b=t\}$. The following explicit sets cover every **even** target $0\le t\le N$ and give upper bounds on the smallest achievable peak on that interval.

| Endpoints tested | Peak of the supplied all-even witness |
|---|---:|
| 30, 40, 50, 60, 70 | 4 |
| 80 | 5 |
| 90, 100, 110, 120, 130, 140, 150 | 6 |

Each all-even witness is $A=2B$, so $r_A(2m)=r_B(m)$ and $|A|=|B|$. Existing ordinary-prefix witnesses can be doubled in the same way. For example, a known cap-4 basis through 45 already yields cap 4 on even targets through 90, stronger at that endpoint than this search. The finite optima for mixed even and odd elements are not determined by the table. [Point lists](witnesses.json) · [All counts summarized](check-results.txt) · [Grekos–Haddad–Helou–Pihko, §6.5](https://doi.org/10.1016/S0022-314X(03)00108-2) · [Ordinary prefix certificates](../../finite-additive-prefixes/exhaustion/README.md)

**Correction at $N=150$.** The all-even witness has 17 elements. A second 17-element witness includes the odd element 61:

$$A=\{0,2,6,8,14,18,20,24,46,50,58,60,61,68,88,90,124\}.$$

Both peaks equal 6. In the mixed witness, removing 61 leaves target 122 uncovered; its only representation is $61+61$. The earlier calculation doubled the reported cardinality of the all-even set along with its elements; the claimed reduction from 34 elements to 17 is withdrawn. The mixed witness has 257 ordered even-sum pairs across *all* targets and 234 through 150. Its mean on the 76 even targets in the prefix is $234/76$, not $257/76$. For the all-even witness the corresponding prefix count is 245.

**Verification.** Grade C, finite search and direct checks. The underlying report was read independently. No dedicated ChatGPT review, external peer review or Lean formalization is recorded. An independent program recomputed every ordered pair and checked the [even/odd decomposition](../README.md) at each even target through $2N$ for all 14 point lists. The deterministic search reproduces all 13 all-even lists. The mixed example is supplied as a directly verifiable construction. The finite search gives no asymptotic representation bound.

Run `python3 check.py` to verify the point lists and `python3 search.py` to regenerate the all-even witnesses, both from this directory with the Python standard library.
