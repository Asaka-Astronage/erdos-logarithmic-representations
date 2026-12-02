# Three-point local relaxation with cap three: first infeasible targets

This note continues the [pairwise local relaxation](../pairwise-local-relaxation/README.md). It records exact endpoints for the version that shares all moments of order at most three, with representation cap $K=3$ and coverage starting at $M$.

## The relaxation

For each target $s\ge1$, take a probability distribution on subsets $A\subseteq\{0,\ldots,s\}$ with $0\in A$. Every set in its support satisfies $r_A(s)\le3$, and also $r_A(s)\ge1$ when $s\ge M$. Here $r_A(s)$ counts ordered pairs, with a diagonal pair counted once. Across targets, the expectations of $x_ix_j x_k$ (and of all lower-order products) agree for every choice of positive indices present in both local distributions. The relaxation up to $N$ uses the targets $1,\ldots,N$. Adding targets only adds constraints, so infeasibility at $N$ persists for every larger end.

Any actual set gives a feasible point: put all mass of each local distribution on its prefix. An infeasibility certificate for this relaxation is therefore weaker than, and does not imply, a statement about additive bases. The Erdős–Turán conjecture remains open.

## Results

| Coverage start $M$ | Last feasible end (integer witness) | First infeasible end | Certificate |
|---:|---:|---:|---|
| 4 | 15 | **16** | [cubic_4_16.json](certificates/cubic_4_16.json) |
| 5 | 19 | **20** | [cubic_5_20.json](certificates/cubic_5_20.json) |
| 6, 7, 8, 9 | 23 | **24** | [cubic_9_24.json](certificates/cubic_9_24.json) (the same certificate is valid for $M=6,7,8$) |
| 10 | 24 | **25** | [cubic_10_25.json](certificates/cubic_10_25.json) |
| 11, 12, 13, 14 | 28, 30, 30, 33 | not determined | none |

For every start $M\le10$ the relaxation becomes infeasible exactly at the first target where no integer prefix survives. The value for $M=10$ is new here. The values for $M\le9$ reproduce earlier working results with independently generated certificates.

For $M=11,\ldots,14$ the automated search did not refute any end up to 34. This does not show feasibility. The search uses one sufficient refutation method and stops at end 34 for memory reasons.

## Certificates and verification

Each certificate is a sparse integer cubic polynomial for each row $s=1,\ldots,N$. JSON keys are rows. Each term is `[mask, coefficient]`, where bit $i-1$ of the mask is the variable $x_i$ and mask 0 is the constant. A certificate is valid when every row polynomial is nonnegative on every admissible set of that row, the non-constant coefficients of each monomial sum to zero across rows, and the constant terms sum to a negative number. Taking expectations under any feasible point then gives a contradiction.

[check_cubic.py](check_cubic.py) checks exactly these three conditions. It enumerates every Boolean configuration of each row, decides admissibility from the ordered representation count alone, and evaluates the polynomial with exact integer arithmetic (signed digit splitting above 64 bits). It does not use the search code. [verify_witnesses.py](verify_witnesses.py) checks the integer sets that show feasibility one step earlier.

| $M$ | $N$ | Terms | Constant sum | Configurations | Admissible |
|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 903 | −2,357 | 131,070 | 34,449 |
| 5 | 20 | 2,174 | −34,553 | 2,097,150 | 369,063 |
| 9 | 24 | 6,452 | −424,263,475,339,460 | 33,554,430 | 3,853,026 |
| 10 | 25 | 8,301 | −28,694,907,635,326,093,700 | 67,108,862 | 6,510,312 |

The checker also rejects deliberately corrupted certificates. Examples are a certificate truncated by one row, a coefficient moved between rows, and a flipped sign.

Status: computer-assisted, exact integer verification. No Lean formalization and no human expert review yet.

## How the certificates were found

The [search](search/) conditions the shared distribution on single literals $x_j=b$ and tries to refute each branch with a quadratic separating certificate after removing events that already have probability zero. The quadratic step is [conditional.py](search/conditional.py) from earlier work. [sweep.py](search/sweep.py) chooses the branches automatically. It tries $j=1,2,\ldots$ in order and fixes a literal whenever the opposite branch is refuted. [flatten_any.py](search/flatten_any.py) converts the branch certificates into one ordinary cubic certificate. The floating-point linear programs only propose certificates; acceptance depends only on the exact check above.

As a sanity control, the search never refuted an end where an integer witness exists. At those ends the literals it fixed coincide with the witness set.

## Reproduce

From this directory, with Python 3.10 or later and NumPy:

~~~sh
python3 -B verify_witnesses.py
python3 -B check_cubic.py 4 16 certificates/cubic_4_16.json
python3 -B check_cubic.py 5 20 certificates/cubic_5_20.json
python3 -B check_cubic.py 9 24 certificates/cubic_9_24.json
python3 -B check_cubic.py 10 25 certificates/cubic_10_25.json
~~~

The largest check takes about a second.

## Related work

Borwein, Choi and Chu proved $\sup r\ge8$ for bases with full coverage. Hesse proved $\limsup r\ge8$ for asymptotic bases. Both concern actual sets, not this relaxation. [Borwein–Choi–Chu, Theorem 1.1](https://www.sfu.ca/~schoia/paper/erdos.pdf) · [Hesse, Theorem 1.1(1)](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61)
