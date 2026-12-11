# Two flags and finite-field experiments

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. The later six-curve calculation gives a counterexample at p = 9011. Small-prime coverage in these tables does not extend to every inert prime.

**The strongest candidate is $\Gamma_p=K_p\cup\{(x,z,y):(x,y,z)\in K_p\}$.** It has zero misses at all eight sample primes and at two additional inert primes, 101 and 127. On all sufficiently large primes with $(170/p)=-1$, it has size at most $6p$, at most 18 points per affine plane, and at most 1,944 ordered representations of any target. Every cross-flag fiber has at most nine points over the algebraic closure. **Condition (4) on an infinite sequence remains open.** The two copies have common holes, and the mixed sums fill every one observed. Proofs · [All four exact metrics](flags.csv)

## 1. Two copies of K
Here $M=\mathbb F_p^3\setminus3K_p$, $S(x,y,z)=(x,z,y)$. The independent prediction for the overlap of the old holes is $|M|^2/p^3$. The last column includes the cross-flag sums. Entries $n$ and $m$ in the data give the exact ratios $n/p$ and $m/p^3$.

| $p$ | $(170/p)$ | $\lvert\Gamma_p\rvert$ | Max ordered $R_3$ | Max plane | $\lvert M\rvert$ | $\lvert M\cap SM\rvert$ | Independent | Full misses |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|17|0|91|273|17|40|2|0.33|0|
|23|+1|127|375|16|113|9|1.05|0|
|31|−1|177|330|17|339|12|3.86|0|
|37|−1|213|402|18|481|18|4.57|0|
|41|−1|237|372|18|707|18|7.25|0|
|47|−1|271|399|18|996|23|9.55|0|
|59|−1|345|390|18|2084|55|21.15|0|
|71|−1|417|396|18|3566|105|35.53|0|
|101|−1|597|432|18|9970|181|96.48|0|
|127|−1|753|438|18|20039|320|196.04|0|

The swap fixes a plane. At 71, 51 of the 105 common holes are fixed points. A uniformly chosen mask of the observed size would have expected overlap 85.24 with its own swap, compared with 35.53 for two independent masks. This distinction matters when interpreting excess overlap. At 127, mixed sums cover all 320 common holes. [Overlap diagnostics](overlap.csv) · [Larger-prime counts](flag_stress.csv)

**A second fixed candidate**, $K_p\cup L K_p$ with $L(x,y,z)=(y,z,x)$, also has zero full misses on the eight sample primes. At 71 its four metrics are $421/71,378,18,0$. Its old-hole overlap is 30 against 35.53 expected. More generally every $L(x,y,z)=(\lambda y,\mu z,x)$ with nonzero scalars has at most 18 points per cross fiber, uniformly in the scalars and the prime $p>5$. Thus both fixed candidates satisfy (1)–(3) on the inert sequence. At 71 the swap union has about 34 unordered triples available per target on average. Exhaustive covers at these sizes do not distinguish eventual full coverage from a very small positive limiting miss fraction. [Cross-type counts and both overlap baselines](overlap.csv)

**Optimizing the overlap.** Minimizing $|M\cap LM|$ over the $(p-1)^2$ scaled cycles produced old-hole counts **0, 0, 0, 0, 0, 2, 7, 18** in prime order. At 71, $(\lambda,\mu)=(46,51)$ cuts the overlap to 18 against a grid mean of 35.5320. The full union has size 420, maximum $R_3=375$, plane maximum 18 and zero misses. This gain measures selection over 4,900 trials. A fixed pair $(3,1)$, selected on 31, 37 and 41 within $[1,12]^2$, gave **12, 28, 43** old holes on 47, 59, 71 against **9.55, 21.15, 35.53** expected. The improvement did not carry over to those held-out primes. [Search rule and every selected set](partners.csv)

**The opposite-sign partner is excluded for every linear image of K in good characteristic.** The colored discriminant pulls back by $L^{-1}$. Its squarefree equation has leading form proportional to $-3X^{10}$, and its leading form on a generic fixed-$X$ slice is proportional to $Y^4$. These recover both the plane and the line of the flag. Equal branch supports force the same flag and a square proportionality factor. At 71, K and its swap have 176,361 targets with equal nonzero signs, 171,190 with opposite signs, and 10,212 where exactly one discriminant vanishes. Independently constructed triples outside the linear orbit of K remain open. Explicit cubic and flag proof · [Sign counts](discriminants.csv)

The baseline uses the genuine point set. For example at 71 K itself has maximum 96. The prior value 114 sums over color labels, which counts the shared origin more than once. The support agrees. Prior counting code


## 2. A nonplanar Jacobian with no rational zeros
**Yes, all the colored fold components can be conjugate.** Take three cube cosets in the split or nonsplit quadratic torus with $s^2=-3$. Write $A_i+sB_i=h_i(t+s)^3$ and integrate $(A_i^2,A_iB_i,B_i^2)$. The three Gauss images occupy disjoint parts of a Veronese conic. The resulting nonplanar degree-seven triple has zero rational Jacobian zeros at every requested prime on its specified domain. For $p\equiv2\pmod3$ that domain is all of $\mathbb F_p^3$. A second integration using the speed $1+\kappa/t^8$ gives genuine poles at zero and infinity with the same property on its open domain. Construction, domain and proof

On nonsplit primes the polynomial colored map nevertheless has at least $(p^3-O(p^{5/2}))/343$ misses. A common scalar projection forces a collision, and its nonsingular fiber product forces a positive density of collisions. At 71 the colored triple misses 131,353 targets out of 357,911. The union allows more color assignments and misses 4,315. [Projection checks](projection.csv) · [Colored counts for all primes](folds.csv)

| Route 2 set at $p=71$ | Size / $p$ | Max ordered $R_3$ | Max plane | Full misses / $p^3$ | Colored Jacobian zeros |
|---|---:|---:|---:|---:|---:|
|Three two-reciprocal curves|207/71|120|9|5415/357911|5009|
|Three rotated Dickson $D_5$ graphs|211/71|132|13|3965/357911|5242|
|Torus degree seven|211/71|111|14|4315/357911|0|
|Torus with two poles|210/71|102|13|4616/357911|0|
|Elliptic $(x,y,x^2)$|71/71|24|4|301341/357911|—|
|Three cyclic elliptic images|211/71|108|12|4196/357911|—|

The reciprocal curves use pole pairs $(0,1),(2,4),(3,6)$. The Dickson graphs use cyclic permutations of $(t,t^2,D_5(t,a))$, $a=1,2,3$. Their colored folds persist. For $E:y^2=x^3-x$, a group-law triple $P+Q+R=O$ lies on a line $y=mx+b$ when all three points are affine. Its vector sum equals $(m^2,m^3+3b,m^4+2+4mb)$ by Vieta. At 71 the 4,970 ordered group-zero triples gave just 857 vector sums. The group law constrains those triples to a surface. The observed union miss fractions for the three elliptic images at 47, 59 and 71 are 1.272%, 1.152% and 1.172%. [All four metrics at every prime](curves.csv) · [Group-law counts](elliptic.csv)


## 3. Multiplicative subgroups and discrete constructions
**The closest subgroup example was $(p,|H|)=(23,79)$.** It covers every nonzero target, has maximum $R_3=91$, and meets a plane in at most nine points. Its sole miss is zero. Multiplication by $H$ explains the importance of zero. Every represented zero occurs in a free orbit of $|H|$ ordered triples, while every nonzero missing orbit has exactly $|H|$ targets. Any $H$-invariant coset union with $|H|\to\infty$ and bounded $R_3$ must therefore miss zero.

I tested the two divisors of $p^2+p+1$ straddling its square root, omitting the trivial group, and three cosets whenever the subgroup order was at most $4p$. For 17, 41, 59 and 71 the norm order is prime. The full norm group there has quadratic size. At 47, three cosets of the order-61 subgroup cover everything, but the maximum ordered count is 1,098. A subgroup of order dividing $p-1$ lies on the scalar line, as does a scalar field-trace image. [Every subgroup and coset test](geometry.csv)

**Larger-prime check.** Testing every eligible $(p,q)$ with $73\le p\le379$, $2p\le q\le4p$, $q\mid p^2+p+1$ produced no further one-hole example. At $(137,511)$ there are 6,133 misses and $R_3(0)=0$. At $(347,1327)$ there are 18,579 misses (0.04447%), maximum $R_3=210$, and maximum plane intersection 21. At $(283,1101)$ only four nonzero orbits are missed, but $R_3(0)=15,414$. The size ratios vary across this scan, so these counts do not give a fitted decay exponent. [Exact stress results](norm_stress.csv)

| Other discrete sets at $p=71$ | Size / $p$ | Max ordered $R_3$ | Max plane | Misses / $p^3$ |
|---|---:|---:|---:|---:|
|First $p$ powers of a norm-group generator|71/71|18|7|300373/357911|
|Three multiplicative translates of that segment|213/71|96|13|3958/357911|
|Bose–Chowla logarithms, base-$p$ digits|71/71|21|8|299969/357911|
|Three translates of the digit lift|213/71|180|16|61457/357911|
|Three quadratic-character splices|209/71|132|14|8204/357911|

For the digit lift take the three digits of $\log_g(T+t)$ for a cubic field generator $T$ and primitive $g$. Three logarithms determine the three parameters up to permutation because the corresponding monic cubics agree at $T$, and their difference has degree at most two. For a vector sum modulo $p$ there are at most $3^3$ lifts of its three integer digit sums. Thus the lift has $R_3\le162$ uniformly. A set of size $p$ has at most $\binom{p+2}{3}$ unordered triples, explaining the large coverage deficit of each single segment or digit set. The splices use $(t,(2+\chi(t))t^2,(4+j\chi(t))t^3+jt)$ for $j=1,2,3$. None of these rows establishes a power saving. [All discrete metrics](geometry.csv) · [Field choices](fields.csv) · [Bose–Chowla argument](https://arxiv.org/abs/2104.12711)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 flags.py
```
