# Eight ordered representations under residue-class hypotheses

Let $A\subseteq\mathbb N_0$. Write $r_A(n)$ for the number of ordered representations of $n$ as $a+a'$ with $a,a'\in A$, counting a diagonal pair once. Write $A_b(x)$ for the number of $a\le x$ in a specified residue class $b\pmod q$, and $D$ for the upper natural density of $\mathbb N_0\setminus(A+A)$.

The following statements all conclude that $r_A(n)\ge8$ for infinitely many $n$.

| Modulus and hypothesis | Lean declaration |
| --- | --- |
| Modulo 3, $D<5/54$ and $\liminf A_b(x)/\sqrt x=0$ for some $b$. | `et749_mod3_density` in `Three.lean` |
| Modulo 4, $D<1/64$ and $\liminf A_b(x)/\sqrt x=0$ for some $b$. | `et749_mod4_density` in `Density.lean` |
| Modulo 4, $D=0$ and $\liminf A_b(x)/\sqrt x\le (1/97)\liminf A(x)/\sqrt x$ for some $b$, with $A(x)=\lvert A\cap[0,x]\rvert$. | `et749_mod4_relative_density` in `Ordinary.lean` |

The two lower limits in the last row can use different sequences of scales. The archive also contains the corresponding order-two asymptotic-basis theorems and an Abel-weighted imbalance criterion. Erdős–Turán and the lower-density problem Erdős #749 remain open. Human expert review is pending.

## Reproduction

[Download the Lean project, written proof, and arithmetic checks](et-residue-bounds.zip). With Elan, Python 3, and unzip installed, run from the extracted `residue-lean` directory.

```sh
lake exe cache get
sh check.sh
sh check.sh --replay
python3 -B check_constants.py
```

`Check.lean` prints the theorem statements and axiom dependencies. The results use `propext`, `Classical.choice`, and `Quot.sound`. The written proof labels several further modulus estimates as paper results.

## Prior work

Konstantoulas gives infinitely many ordered counts of at least 6 when $D<1/10$. Li–Zhang improve the density threshold for 6 to $7/32$ and give a separate Abel-density criterion for infinitely many counts of at least 8. Borwein–Choi–Chu’s Theorem 1.1 gives a supremum bound of 8 under full coverage. The results here use an imbalance among the addends in integer residue classes. The same criteria were not found in the sources examined. Hesse (29 November 2026, Theorem 1.1) proves eight infinitely often for every asymptotic basis, and in part (2) when the missing sums have small upper Abel density, which largely subsumes the conclusions here. [Hesse](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61) · [Konstantoulas](https://www.impan.pl/shop/publication/transaction/download/product/82814#page=2) · [Li–Zhang](https://arxiv.org/html/2605.30922v1) · [Borwein–Choi–Chu](https://www.sfu.ca/~schoia/paper/erdos.pdf)
