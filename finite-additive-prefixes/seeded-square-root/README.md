# Exact holes in finite square-root sampling experiments

For each coefficient $c$ and seed, generate a set $A\subseteq[0,2^{20}]$ using the square-root sampling rule below. Count the **ordered** representations $r_A(n)=\#\{(a,b)\in A^2:a+b=n\}$. A hole is an integer with $r_A(n)=0$.

At $c=2.55$ all five samples have holes in $[2^{19},2^{20})$. The exact counts in seed order are **15, 13, 22, 36 and 27**. At $c=3.00$ the earlier baseline has **1, 1, 0, 0 and 0** holes there. Some coverage fractions round to 1.0000 even though a missing sum remains. These integers correct the estimates inferred from rounded coverage in the preliminary reports. [Per-sample counts](samples.csv)

## Five seeds per coefficient

The last two columns average first over the indicated interval where applicable, then over the five seeds. Every row refers to $[2^{19},2^{20})$, an interval of 524,288 integers. For each seed, its peak is the largest value of $r_A(n)$ in that interval.

| $c$ | Seeds, in order | Holes for each seed | Mean of the five peaks | Mean ordered count |
|---:|---|---|---:|---:|
| 1.00 | 1–5 | 109544, 105304, 106437, 108306, 110420 | 20.8 | 3.154 |
| 1.50 | 1–5 | 13676, 15480, 15756, 14533, 16238 | 30.4 | 7.079 |
| 2.00 | 1–5 | 868, 925, 909, 920, 1238 | 42.8 | 12.579 |
| 3.00 | 1–5 | 1, 1, 0, 0, 0 | 69.2 | 28.260 |
| 2.25 | 21–25 | 168, 131, 205, 258, 202 | 50.0 | 15.801 |
| 2.35 | 21–25 | 84, 68, 88, 114, 101 | 53.2 | 17.311 |
| 2.45 | 21–25 | 36, 30, 45, 63, 41 | 54.8 | 18.795 |
| 2.55 | 21–25 | 15, 13, 22, 36, 27 | 56.0 | 20.465 |

The assertion in the baseline report that all five $c=3$ samples completely cover $[2^{18},2^{20})$ is withdrawn. The full lists of holes in this larger interval are $\{846115\}$ for seed 1, $\{739181\}$ for seed 2, and $\{338375,523209\}$ for seed 4. Seeds 3 and 5 cover the entire interval. Membership tests independently excluded every decomposition of each of those four integers.

There is also a correction to the reported growth factor. For each $c$, let $M_k$ be the mean of the five peaks in $[2^k,2^{k+1})$. For the four new coefficients, $(M_{19}/M_{10})^{1/9}$ is respectively **1.0418, 1.0412, 1.0373 and 1.0387** per dyadic step. The preliminary estimate of 1.55 per step is withdrawn. The data concern these finite seeds and intervals. They establish neither a critical coefficient for complete coverage nor an asymptotic growth law. [All 840 dyadic rows](dyadic.csv)

## Sampling rule

Set $N=2^{20}$, include zero, and visit $n=1,\ldots,N$ in increasing order. If $n\le c^2$, include it without advancing the generator. Otherwise update $s\gets(1103515245s+12345)\bmod 2^{31}$ from the specified seed and include $n$ if $s/D<c/\sqrt n$. The earlier grid (seeds 1–5) uses $D=2^{31}$ and the new grid (seeds 21–25) uses $D=2^{31}-1$. The strict comparison and the treatment of forced inclusions determine the point set. The generator makes each experiment deterministic.

The sample table records the size, largest element, last missing sum at or below $2\max A$, and the total count on the upper test interval. The last missing sum near the boundary can be a poor measure of coverage much farther inside. The dyadic table gives exact holes, peak and total for each half-open interval $[2^k,2^{k+1})$, $0\le k\le20$. Divide the total by $2^k$ to reconstruct its mean. The sample table records $r_A(2N)$ separately.

## Verification and prior work

Grade C finite computation. All 420 rows of the new experiment and all 420 rows of the comparison experiment were checked against the originating tables at their recorded precision. The original new-grid program also reproduced its CSV byte for byte. Two counting methods agreed on every published row. No separate ChatGPT referee report, Lean proof or external peer review is recorded.

Run either command from this directory. The first uses only Python 3's standard library. The second uses gmpy2 (tested with version 2.3.2). Both compare the output byte for byte to the checked-in CSVs. [Reproduction program](reproduce.py)

~~~sh
python3 reproduce.py --method pairs
python3 reproduce.py --method packed
~~~

The first method counts each diagonal pair once and each unordered off-diagonal pair twice. The second independently checks every sampled point using the integer comparison $(20s)^2 n < ((20c)D)^2$ and squares $\sum_{a\in A}2^{16a}$ as an integer. Each base-$2^{16}$ digit of the square is one ordered representation count. Since $r_A(n)\le |A|<2^{16}$, no carries occur. In both methods $\sum_{n=0}^{2N}r_A(n)=|A|^2$ is checked.

For context, the Erdős–Turán conjecture concerns unbounded representation counts for an **infinite** asymptotic basis of order two. Erdős's probabilistic construction gave an infinite basis with logarithmic control. For comparison with the present sampling weights, an ideal model with independent choices of probability $\min(1,c/\sqrt n)$ has interior expected ordered count tending to $\pi c^2$ as $n\to\infty$ with $n\le N$. The convolution of the two inverse square roots tends to $\int_0^1[x(1-x)]^{-1/2}\,dx=\pi$. The forced endpoint and diagonal corrections vanish in this limit. This model calculation supplies a reference value for the table. The finite seeded generator does not provide independent inclusion trials. [Erdős and Turán (1941)](https://doi.org/10.1112/jlms/s1-16.4.212) · [Erdős (1954)](https://acta.bibl.u-szeged.hu/13757/)
