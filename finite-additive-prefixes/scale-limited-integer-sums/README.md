# Scale-limited representations of positive integers

Choose a finite subset of the integers. Each positive target $1\le n\le N$ must have a representation $x+y=n$ with $|x|,|y|\le cn$. Count all ordered representations, including the diagonal once, and impose the cap $K$ at every integer sum. Zero is optional as a target.

| Ordered cap | Values of $c$ | Largest witnessed $N$, in the same order |
|---|---|---|
| 2 | 1, 2, 3, 4, 6, 8 | 4, 6, 8, 13, 15, 20 |
| 3 | 1, 2, 3, 4 | 10, 11, 17, 19 |
| 4 | 2 | 65 |

Every listed set was recounted directly. The integer SAT model returned UNSAT at the next endpoint in each case. No independently checked UNSAT certificate is supplied. The table therefore distinguishes witnessed endpoints from the solver evidence for maximality. [Witness sets](witnesses.json) · [Recount](checked-witnesses.txt)

[Counting arguments](counting.md) give an elementary obstruction as the allowed imbalance tends to zero, the two-sided short-difference obstruction for Sidon sets with fixed $c$, and a small-summand count. These paper arguments are author drafts, with no recorded separate ChatGPT review, Lean proof or A/B/C grade. The finite problem follows the scale restrictions in Nešetřil and Serra, §4. The cap-two argument uses Erdős’s short-difference method. Priority for the other observations is unconfirmed. [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)

The direct verifier uses Python 3. The boundary search also requires Kissat on the executable path. For example, the last command tests endpoints six and seven at cap two.

~~~sh
python3 -B verify.py
python3 -B balance_check.py
python3 -B midband_check.py
python3 -B restricted_z.py 2 2 pos 7 60 6
~~~

[Nonnegative prefixes, independent cap-five enumeration and fractional weights](nonnegative/README.md)
