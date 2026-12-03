# An all-length gap for the pairwise local relaxation

For each target $n\ge1$, take a distribution on subsets $A\subseteq\{0,\ldots,n\}$ containing zero. Its support must satisfy $1\le r_A(n)\le4$, where $r_A(n)$ counts ordered sums and counts a diagonal pair once. Across targets, impose equality of every shared singleton and pair moment. This defines the local linear relaxation considered here.

One explicit system of rational moments works for **every positive target**. The proof gives complete local distributions through target 34, then constructs the remaining distributions from a fixed 116-atom table and a randomized choice on the remaining matching edges. Each target can use its own distribution. [Working proof in Japanese](PROOF.ja.md) · [Rational witness](start1.json.gz)

In the integer problem, a single set must satisfy every target constraint. Exact enumeration gives eight prefix sets through target 55 and zero through target 56. The prefix search starts from $\{0\}$ and, for each target $n$, tries both including and excluding $n$. Earlier counts stay fixed. This establishes an integrality gap for the specified relaxation. The working proof also verifies compatibility with the stated interval and terminal inequalities. [Exact checker](verify.py)

Borwein, Choi and Chu proved an ordered representation lower bound of eight for bases with full coverage. Their polynomial degree table imposes a cap on every coefficient of the square. Hesse proved an infinitely-often lower bound of eight for asymptotic bases. These precedents concern actual sets. [Borwein–Choi–Chu, Theorem 1.1 and Table 1](https://www.sfu.ca/~schoia/paper/erdos.pdf) · [Hesse, Theorem 1.1(1)](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61)

## Reproduce

From this directory, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B verify.py
~~~

The checker uses standard-library integer and rational arithmetic. It verifies the finite weighted rows, the fixed table, the matching inequalities for targets 35 through 255, the constants for the uniform tail estimate, and the integer prefix count. The analytic argument for all targets is in the working proof.

[All-length construction for coverage from 4](../working-notes/local-moments/16/START4.md) · [Earlier finite and structural arguments](../WORKING-NOTES.md)
