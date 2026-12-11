# Non-curve three-bases and weaker row hypotheses

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. Read the weak-row implication together with the subsequent independent audit. Its pointwise conclusion and exponential-moment conclusion have different hypotheses.

**Verdict.** Exact three-factor digit tilings in the cyclic group force a pure-triple peak of at least $p^2$. Overlapping constructions escape this theorem. A discrete-log construction followed by finite repairs gave full cyclic **and** digit-vector rows at all five sample primes. The largest, at $p=41$, has 151 points, ordered maxima 132 (cyclic) and 135 (vector), and plane maximum 13. There is no uniform repair or prime-sequence theorem here.

**The plane condition can be relaxed substantially for the pointwise integer target.** Section 4 proves that bounded pair multiplicity, a subpower-of-log triple maximum, plane cap $O(\log p/\log\log p)$, and line cap $O(\sqrt{\log p/\log\log p})$ suffice at a fixed large depth, assuming coverage, the stated size bound, and a suitable prime sequence. Even a growing pair maximum $o(\log\log p)$ gives a sublogarithmic integer bound when the incidence caps are as above. This identifies a different quantity to measure in the subgroup search. At $p=109$, adjoining zero gives exact coverage with pair maximum 6, triple maximum 267 and plane maximum 19. Six other subgroups in the same size-selected scan have a large peak at zero. Neither an unconditional $T1$ nor an unconditional $o(\log n)$ basis follows.

## 1. What the digit basis actually does
All representations here are ordered and allow repetition. Write $N=p^3$, and use least nonnegative digits, least significant first. The three axes have union size $3p-2$. Choosing one term from each axis in prescribed order gives exactly one witness per cyclic target. The top axis $p^2\mathbb Z/N$ alone gives **exactly $p^2$** ordered triples at each target in itself. The digit-plane maximum of the union is **$2p-1$**. A coordinate plane contains two axes, and any plane containing at most one axis meets each other line in at most one point (a plane containing an axis passes through zero). The same pure-axis obstruction works in the vector group.

**Exact factorization barrier.** Let $A_1,A_2,A_3\subset\mathbb Z/p^3$ have $p$ elements apiece. If $A_1+A_2+A_3$ is the whole group, one $A_i$ is a coset of $p^2\mathbb Z/p^3$. Thus any uncoloured set containing the three factors has $\max R_3\ge p^2$, digit-line cap at least $p$, and digit-plane cap at least $p$. The peak has the sharp order in this class, as even the ordinary axes have maximum $O(p^2)$ because fixing the three labels and two parameters determines the last parameter uniquely.

*Proof.* The $p^3$ coloured choices give a bijection. At a primitive $p^3$-rd root $\zeta$, the product of the three mask polynomials $A_i(\zeta)=\sum_{a\in A_i}\zeta^a$ vanishes. For a vanishing factor, its polynomial of degree below $p^3$ is divisible over the rationals by
$$
\Phi_{p^3}(X)=1+X^{p^2}+\cdots+X^{(p-1)p^2}.
$$
The quotient has degree below $p^2$. Its coefficients therefore repeat unchanged in each of $p$ consecutive blocks of the product. The mask is binary with weight $p$, so exactly one residue class modulo $p^2$ occurs, in full. Two arbitrary terms of that coset uniquely determine the third at every target of its triple coset. This is the prime-power mask-polynomial mechanism in cyclic tiling theory. [Malikiosis, *On the structure of spectral and tiling subsets of cyclic groups*](https://arxiv.org/abs/2005.05800)

The same mask argument also covers any positive, exactly constant coloured multiplicity with arbitrary nonempty factor sizes, since a vanishing binary mask is a union of complete top-digit cosets. This includes arbitrary nonlinear relabellings, modular carries and unrelated factor maps whenever three $p$-point factors still give exact coloured coverage. It leaves open almost-covering coloured triples and full **uncoloured** coverage using several different label patterns. More generally, for any $m$-point subset $C$ of a candidate, $\max R_3\ge m^3/|3C|$. An arithmetic progression of length $m$ inside a range construction costs at least $m^3/(3m-2)$, even after reducing its sums modulo $N$, provided its elements stay distinct. Also $m$ points on one top-digit line cost at least $m^3/p$.


## 2. Literature and cyclic experiments
| Construction checked | What carries over to the present problem |
|---|---|
| Rohrbach, Hofmeister, Hämmerer–Hofmeister, Mrose | Hämmerer–Hofmeister address Rohrbach’s two-summand interval question. The range problem optimizes the length of an interval covered with a given order and number of denominations. Hofmeister's three-denomination regime also varies the allowed number of stamps. An interval of length $N$ gives modular coverage, but a range or a small cardinality gives no pointwise upper bound. Progression components can be tested by §1. [Rohrbach](https://doi.org/10.1007/BF01160061) · [Hofmeister, *Asymptotische Abschätzungen für dreielementige Extremalbasen*](https://www.ias.edu/sites/default/files/library/pdfs/hs/cos.pdf#page=212) · [Hämmerer–Hofmeister](https://doi.org/10.1515/crll.1976.286-287.239) · [Mrose, 1979, pp. 118–124](https://abhandlungen.math.uni-hamburg.de/archiv.php?vol=48) |
| Jia, Nathanson, digit partitions | The balanced $g$-adic partition gives a thin integer basis of order three. Membership counts $O(x^{1/3})$ control average scale. The disjoint three-single-digit specialization is exactly the axes example. Cyclic Cayley digraph diameter likewise supplies a covering parameter. [Jia–Nathanson result, Theorem 3](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=8) · [Hsu–Jia](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/2002/2002-02.html) |
| Singer, Bose–Chowla | A Singer difference set controls $a-b$ at modulus $p^2+p+1$. Bose–Chowla gives a $p$-element $B_3$ set at modulus $p^3-1$, so at most six ordered triples per sum. A $p$-point component can cover at most $\binom{p+2}{3}$ targets. Taking representatives and multiple cyclic images is tested below. [Singer](https://doi.org/10.1090/S0002-9947-1938-1501951-4) · [Bose–Chowla](https://doi.org/10.1007/BF02566968) |
| Bounded modular two-bases and Sidon three-bases | The finite cyclic two-basis result discussed by Konyagin–Lev bounds order two. An exact two-basis in a group of size $N$ has at least $\sqrt N$ points, giving average triple multiplicity at least $\sqrt N$. Pilatte's three-basis controls pairs. The additional maximum needed here is at order three. [Konyagin–Lev](https://math.haifa.ac.il/seva/Papers/ErTur.pdf) · [Pilatte](https://arxiv.org/abs/2303.09659) |

I found no theorem in these sources supplying simultaneous three-term coverage, triple bounds and digit incidence along the required sequence. As a concrete check on range constructions, Fried’s interval two-basis contains the entire progression from 0 through its parameter $t$. Section 1 gives a pure-triple lower bound of $(t+1)^3/(3t+1)$ whenever those elements survive reduction. [Fried, pp. 303–304](https://acta.bibl.u-szeged.hu/15189/1/math_052_fasc_003_004_303-305.pdf)

The following constructions use the actual cyclic operation.

- **Triangular raw digits.** Use $t+pt^2+p^2t^3, pt+p^2t^2, p^2t$ modulo $N$. Successively solving the three digits proves coloured coverage. The last factor is the forced coset.
- **Four quadratic shears.** Apply $x\gets x+z^2, y\gets y+x^2, z\gets z+y^2, x\gets x+z^2$ in order in the digit cube to all three axes and encode. This ambient bijection need not preserve cyclic sums. **Rotated carries** use the three cyclic permutations of the digits of $[t+pt^2+p^2t^3]_N$, retaining the overflow of $t^2$.
- **Bose–Chowla.** Take exponents of $T+t$ in the polynomial basis of $\mathbb F_{p^3}$ relative to a primitive generator. The exponent representatives lie in $[0,N-2]$. At a fixed target modulo $N$, the raw integer sum has at most three lifts. Each raw sum has at most six ordered representations by the $B_3$ property modulo $N-1$. Thus the cyclic maximum is at most 18 after transfer. With $k$ **translates of the same set**, the maximum is at most $18k^3$, including mixed labels. The missing estimate for fixed $k$ is coverage. The digit-plane bound also requires proof. Independently chosen units preserve each component's pure bound, while mixed-unit triples require a separate count.
- **Finite repairs.** Begin with three seeded independent unit images and translations. Target the least cyclic hole $v$ and draw up to 20 values $s$ from the occupied pair sums. Adjoin the candidate $v-s$ covering the most current holes through one new and two old terms. Ties use sample order. The cyclic run has an additional $p$-point budget. All five finish within it. A second pass performs the same repair in the digit vector group, retaining the entire cyclic basis. No repair-size estimate for increasing primes is assumed.

Each cell below is **(holes, maximum ordered $R_3$, maximum digit plane)**. The CSVs also report exact size and pair maximum. No parameter selection by best seed was used.

| Cyclic family | 11 | 17 | 23 | 31 | 41 |
|---|---:|---:|---:|---:|---:|
| Digits | 0,226,21 | 0,505,33 | 0,892,45 | 0,1576,61 | 0,2701,81 |
| Triangular raw | 0,175,21 | 0,367,33 | 0,628,45 | 0,1096,61 | 0,1867,81 |
| Four shears | 12,66,9 | 46,66,11 | 174,87,11 | 358,93,12 | 818,90,12 |
| Rotated carries | 60,66,9 | 105,69,9 | 284,84,10 | 695,84,18 | 1136,93,12 |
| Six Bose–Chowla translates | 0,411,15 | 0,483,17 | 2,543,19 | 1,552,20 | 2,576,18 |
| Three Bose–Chowla unit images | 3,69,10 | 48,90,11 | 110,90,11 | 252,87,12 | 702,90,12 |
| After cyclic repair | 0,75,10 | 0,90,11 | 0,126,12 | 0,108,13 | 0,120,13 |

For the six translates, the uniform cyclic bounds are $R_3\le3888$ and $R_2\le144$. Indeed the base cyclic pair count is at most four by the two raw lifts and the Bose–Chowla pair bound of two, and there are 36 ordered labels. These bounds hold for **every** prime. Adding a fixed cyclic translation to a digit point gives one of at most four vector translations, since each of the two incoming carries is zero or one. Thus the six-copy digit plane and line caps are each at most 24 times the corresponding cap of the base digit set. Under §4, power-saving coverage and the weaker digit-incidence bounds would suffice for pointwise T1 for this family. One or two holes at three primes do not prove a power saving on an infinite sequence. The independent-unit rows have smaller observed peaks and their mixed counts lack this guarantee.

### Rows covering both groups

| $p$ | Points added in cyclic repair | Vector holes then | Further points added | Final size | Cyclic $R_3$ | Vector $R_3$ | Vector $R_2$ | Plane | Line |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 1 | 2 | 1 | 35 | 75 | 78 | 8 | 10 | 3 |
| 17 | 4 | 12 | 3 | 58 | 93 | 117 | 8 | 11 | 4 |
| 23 | 9 | 19 | 4 | 82 | 132 | 123 | 8 | 12 | 4 |
| 31 | 14 | 21 | 5 | 112 | 126 | 129 | 9 | 13 | 4 |
| 41 | 22 | 50 | 7 | 151 | 132 | 135 | 8 | 13 | 5 |

For an asymptotic cyclic candidate, the wave-2 transfer still works. Every covered cyclic target gives its vector of digits in $3(B'+C)$, with $C=\{(0,i,j):0\le i,j\le 2\}$, by correcting the incoming carries on one term. A vector target in $3B'$ allows at most nine cyclic targets. An affine translate preserves incidence, including line incidence. Pair counts transfer by the same argument with at most four carry patterns before the nine translates. A power-saving deficit survives. A constant number of extra translates restores coverage (§4). [Wave-2 reduction, §3](../w2_smallchar_alt/README.md)


## 3. What depth one would actually require
Write $F(x)=\log x/\log\log x$. Work on primes with $1<q_0\le p_{k+1}/p_k\le Q_0<\infty$. At fixed depth $d$, the integer scale is $M=p^{3d}$ and $\log n\asymp\log p$ on each relevant stage. Pure-stage coverage follows by extending any triple of legal parents one row at a time. If the ordered row maximum is $T_p$, this gives $T_p^d$. In particular a bound $T_p=(\log p)^{o(1)}$ survives **every fixed depth** at sublogarithmic cost. The distinction matters for $T_p\asymp F(p)$, whose square already exceeds $\log p$. The integer carry corrections and heights cost constants for fixed $d$. [the order-h lift, §§2,5–6](../../ORDER-H.md)

Here is a sufficient **stage-level** replacement even for $d=1$. Let $P$ be the old integer set and $U$ the new vector table. Encode the residue of an old integer sum $z$ as $e(z)=E^{-1}([z]_M)$. Form $w_a(e)=\sum_{z:e(z)=e}r_{P,a}(z)$ for $a=1,2$. Besides $3U=V$, require, uniformly in the stage, for $f=F$ or a desired nondecreasing $f=o(\log)$,
$$
 \max R_3(U)\ll f(p),\qquad
 \|w_2*1_U\|_\infty+\|w_1*1_U*1_U\|_\infty\ll f(p).
$$
Convolution is in the vector group. These tests only concern the actual history. For each of the finitely many carry, height and correction choices, ordinary addition fixes one vector target, so each type of integer triple is bounded by the displayed tests. The covering intervals overlap as in §6, and each integer has only $O(1)$ possible largest stages. This proves the pointwise conclusion with those hypotheses. If the old pair weights are bounded, tests on the distinct supports suffice up to constants since each residue has $O(1)$ integer lifts. Testing unweighted supports without controlling the weights can underestimate by an arbitrarily large factor.

At $d=1$ the table is just a global affine image of the row. Its one translation reindexes the targets in those suprema. There are no independent suffix shifts for the maximum over targets. The order-two Theorem L uses $d=16$ for concentration of projected old points followed by independent prefix shifts. The order-three proof uses a different, sufficiently large fixed depth. A bound on new-only triples or planes does not itself verify either mixed test in this argument. [Theorem L, finite mixed lemma](../../THEOREM-L.tex) · [Order-three referee report](../w1_review/README.md)

**A concrete barrier at depths 2 and 3.** In the the order-h lift argument the final old-sum fibres for two old terms must lie in affine dimension at most two. Even saving just one row for this terminal step fails for some admissible inputs, for *every choice* of the linear coordinates. To see this, take a Bernoulli $D\subset\mathbb F_p^{3d}$ of density $p^{-d}$, so $|D|\le 2p^{2d}$ with high probability. For a fixed projection onto $d-1$ rows, the $p^{3(d-1)}$ fibres are independent samples inside affine 3-spaces. At $d=3$ the probability of exactly four points tends to $e^{-1}/24$. Four random distinct points are affinely independent with probability $1-O(p^{-1})$. At $d=2$ use monotonicity from density $p^{-3}$. The probability all fibres pass is at most $\exp(-c p^{3(d-1)})$. Even after summing over $p^{(3d)^2}$ possible matrices it tends to zero. Shorter prefixes only merge fibres. At $d=1$ there is one initial fibre and an admissible $D$ can span three-space. This disproves the small-depth **uniform fibre lemma**. A different mixed estimate specialized to old integer sumsets remains possible.


## 4. A weaker row theorem for the pointwise lift
Let $T_p=\max R_3(\Gamma_p)$, $S_p=\max R_2(\Gamma_p)$, $P_p$ and $J_p$ be the maximum affine plane and line intersections, and $\alpha_p=\max(1,|\Gamma_p|/p)$. Put
$$
 D_p^{\rm geom}=\max(P_p,J_p^2),\qquad S_p^*=\max_{p_j\le p} S_{p_j}.
$$
Use $d=512$, suffix length $s=32$, and $l=d-s$. These are proof parameters. Suppose the prime ratios are as in §3, $3\Gamma_p=\mathbb F_p^3$, $\alpha_p=(\log p)^{o(1)}$, and $T_p,P_p=p^{o(1)}$. The latter bounds allow the polynomial probability savings below. The bound $S_p\le T_p$ follows by fixing a third point. Then the modified the order-h lift construction gives, at a largest stage of prime $p$, the following pointwise contribution, with constants independent of the row parameters:
$$
 \boxed{\quad
 O_d\!\left(T_p^d+(1+S_p^*)\,[F(p)+D_p^{\rm geom}]\right).
 \quad} \tag{A}
$$
The fixed prime-ratio and height constants are implicit. Sum this bound over the bounded number of eligible stages. This is a pointwise theorem. A uniform exponential moment for variable parameters is a separate target.

Consequences for rows of size $p(\log p)^{o(1)}$ on the required sequence are as follows.

| Sufficient row estimates, in addition to coverage | Integer conclusion |
|---|---|
| $S_p=O(1),\ D_p^{\rm geom}=O(F(p)),\ T_p^d=O(F(p))$ | $T1$, the pointwise $r_3(n)=O(F(n))$ |
| $S_p=o(\log\log p),\ D_p^{\rm geom}=O(F(p)),\ T_p^d=o(\log p)$ | $r_3(n)=o(\log n)$ |
| $S_p=O(\log\log p/\log\log\log p),\ D_p^{\rm geom}=O(F(p)),\ T_p^d=O(\log p/\log\log\log p)$ | $r_3(n)=O(\log n/\log\log\log n)$ |

A running maximum of $o(\log\log p)$ still has this growth. In particular $T_p,P_p=(\log p)^{o(1)}$ meet the pure and incidence budgets, including the line test since $J_p\le P_p$. Their elementary consequence $S_p\le T_p$ alone can exceed the second row's budget. For example $\exp(\sqrt{\log\log p})$ is subpower-of-log and exceeds $\log\log p$. Equation (A) does **not** establish that the two proposed caps alone suffice, or their insufficiency for every construction. It specifies an additional test under which the answer is yes.

### Proof of (A)

The main improvement is to separate singleton old fibres before using incidence, and to use the sparsity of pair sums in the last row. All probabilities below refer to selecting a table for the current fixed history, with the old integer set chosen before the new table. Write $H=\mathbb F_p^3$. Use independent uniform translations of $\Gamma_p$ at each legal parent, and an independent uniform linear change of variables $G$, exactly as in the order-h lift. A legal $d$-row word is a new point before applying $G^{-1}$.

**Prefix estimates with variable row bounds.** For $b=1,2$ new terms put $a=3-b$. An old support has size at most $p^{ad}(\log p)^{o(1)}$, since each earlier stage has $O_d((\alpha_{p_j}p_j)^d)$ points and the primes grow geometrically. The running upper envelope of $\alpha_{p_j}$ is also $(\log p)^{o(1)}$. Pad to size $w=\max(|D|,\lceil p^{ad-1/4}\rceil)$. In equations (4)–(5) of the order-h lift, (4) depends only on $w$ and the random projection. In (5) one obtains
$$
 X_i^j\le (\log p)^{o(1)}[w p^{-(3-j)i}+p^{E_j}],\qquad E_j=13+j .
$$
Indeed the trivial initial bound uses $|\Gamma|^{ij}$. In every further step the conditional mean per parent solution is $|\Gamma|^j/p^3$, so it introduces at most another $\alpha_p^j$ into the main coefficient. Use a fixed large multiple of the previous coefficient times $\alpha_p^j$ for the next threshold. The colouring bound on the number of colours gains at most the previous coefficient. The threshold divided by the number of colours is still at least $p^{1-o(1)}$, by the ratios following (6). Dividing also by the single-variable bound $\max(1,S_p)=p^{o(1)}$ leaves failure $\exp(-p^{1-o(1)})$. Depth and the number of inductions are fixed. These losses leave the stated subpower-of-log coefficient, regardless of the larger single-variable bound. At $i=l$ the floor term is absorbed since $as>E_b+1/4$. On good prefix information the sum of conditional terminal means is therefore
$$
 \mu\le X_l^b(|\Gamma|^b/p^3)^s
       \le (\log p)^{o(1)} w/p^{ad}.
$$
The same argument holds at depth $m=l$ with terminal length $s$ and $d$ replaced by $m$. The initial variance condition $m>100$ and the strict floor gaps hold at both depths. Padding is only needed to upper-bound means and prefix counts. Geometric and injectivity tests below can use the original support.

For independent or bounded-colour terminal groups, upper bound each contribution by $B$ and let $\chi$ be the number of colours. The chord bound for the exponential inside each colour and Hölder across colours give $\Pr(Z\ge z)\le(e\mu/z)^{z/(B\chi)}$ for $z>\mu$. Thus for $\chi=O_d(1),\,B\ge1$ and $\mu=(\log p)^{o(1)}$, $z=C_d B F(p)$ suffices uniformly over $p^{3d}$ targets. When $\mu\le p^{-1/4+o(1)}$, $z=C_d B$ suffices. Conditional estimates use only the relevant good prefix event. Separate events can be intersected by adding their unconditional failure probabilities. [Original equations (4)–(7)](../../ORDER-H.md)

**A small-support one-new-point test.** At depth $m\in\{d,l\}$, suppose $|E|^2p^{-3(m-s)}=o(1)$ and $|E|\le p^{2m-1/4}$. With high probability the projection of $E$ onto $m-s$ rows is injective, by the first moment of colliding pairs. For a given target and legal parent, its old label is then unique. Its full new word is forced by that label and the target, so its terminal contribution is at most one. Distinct parents have independent subtrees. Applying the small-mean bound with $B=\chi=1$ gives $O_d(1)$ simultaneously at all targets. This support test requires no incidence bound.

**Two old terms, one new term.** At depth $d$, the expected number of colliding ordered pairs of distinct full old labels after projection to $l$ is at most $p^{4d-3l}(\log p)^{o(1)}$. With high probability the set $E$ of *projected values* of nonsingleton fibres has size at most $p^{d+3s+1}$. Factor the uniform projection in law as $LJ_0$, where $J_0$ is a uniform surjection and $L$ is an independent uniform automorphism of its target. Conditional on $J_0$, the bad projected values in $J_0$-coordinates are fixed. At depth $l$ they pass the preceding small-support test since $2(d+3s+1)-3(l-s)=-d+12s+2<0$. It follows that at most $O_d(1)$ bad legal parents hit any given target prefix. This use of the independent automorphism avoids treating a kernel-dependent set as independent of its projection.

With high probability every old fibre at $l$ has affine dimension at most two. Indeed four affinely independent old labels projecting together have expected count $\ll p^{8d-9l}(\log p)^{o(1)}=o(1)$. Fix such a fibre and a target. As successive suffix coordinates are fixed, the dimension of its containing affine space drops by the rank of the next coordinate projection on its remaining direction space. The sum of these ranks is at most two. At rank zero there is at most one possible next new point. Rank one permits at most $J_p$ choices and rank two at most $P_p$. The remaining direction space is the intersection with the coordinate kernel, independent of the point chosen. Thus the entire bad parent contributes at most $D_p^{\rm geom}$, even with prefix-dependent shifts. A full new word determines its old label uniquely. All the singleton parents have bound one and disjoint terminal subtrees. Their mean is at most $(\log p)^{o(1)}$, and their simultaneous maximum is $O_d(F(p))$. The total unweighted maximum is $O_d(F(p)+D_p^{\rm geom})$.

**A sharper pure pair maximum.** For any fixed target, unordered pairs of distinct $(d-1)$-row parents with the specified prefix sum form a matching, possibly with a single doubled parent as a separate group. There are at most $S_p^{d-1}=p^{o(1)}$ groups. For a group to continue, the adjusted last-row target must be in $2\Gamma_p$. The corresponding shifts are independent between groups and uniform, including the doubled shift since $p>3$. The individual chance is at most $|\Gamma_p|^2/p^3=p^{-1+o(1)}$. A union bound on choices of $k=3d+2$ groups gives $p^{-k+o(1)}$ at the target. A further union over $p^{3d}$ targets is valid. Each surviving group has at most $2S_p$ ordered children. With high probability $\max R_2(U)\le 2k S_p$. No conditioning on this final-row event is used to assert independence in another test.

**One old term, two new terms.** Here $|D|\le p^d(\log p)^{o(1)}$, so its projection at $l$ is injective with high probability. Group by ordered pairs of legal parents at $l$. The old full label in a group is fixed. The number of groups containing a specified parent is $O_d(1)$: apply the small-support test at depth $l$ to the distinct projected old values, factoring the projection as above. Its injectivity exponent is $2d-3(l-s)=-d+6s<0$. Thus groups can be coloured in $O_d(1)$ colours with disjoint subtrees within colours. Truncate each group at $2k S_p$ before applying the tail inequality. Truncation only decreases its mean and preserves the independence. On the simultaneous pure-pair event no truncation changes a group, since it is part of the pure pair count at one full target after subtracting its unique old label. The resulting mixed maximum is $O_d(S_p F(p))$.

**Integer weights and coverage.** For integer pairs, the two-new case costs $O_d(S_p)$ by the pure-pair estimate. The one-old, one-new case has old support $p^d(\log p)^{o(1)}$ and costs $O_d(1)$ by the small-support test at $d$. There are $O_d(1)$ choices of the largest stage at a fixed integer. Thus old pair weights up to the current scale are $O_d(1+S_p^*)$, also when several integer lifts share a residue. In particular this bounds all pairs in the past, by assigning each pair its own largest stage. In the two-old critical test multiply the unweighted bound by this weight. The one-old test has bounded old weight. The pure-stage triple cost is $T_p^d$. The ordinary fixed digit, height and carry sums in the order-h lift now give (A). Prime ratios affect only fixed constants.

For $O(p^{3-\eta})$ holes with fixed $\eta>0$, adjoin $k>3/\eta$ independent translates in addition to the original row. Shifting one slot shows the expected number still missed is $O(p^{3-k\eta})$. The ordered $j$-sum, plane and line maxima increase by at most $(k+1)^j,k+1,k+1$ respectively, by fixing labels. All growth hypotheses and conclusions survive. Likewise one can first discard $O(p^{1-\delta})$ points to bound pairs uniformly if such a deletion is available: the lost targets are at most three times the number deleted times $|\Gamma|^2=p^{2+o(1)}$. [Reviewed translate repair](../w1_review/README.md)

### A version allowing sparse high pair multiplicities

Even $S_p=o(\log\log p)$ can be replaced by a condition on the *number of exceptional targets*. Suppose $T_p,P_p=(\log p)^{o(1)}$ and, for fixed $C,\delta>0$,
$$
   |\{y:R_2(\Gamma_p;y)>C\}|\le p^{2-\delta}. \tag{B}
$$
With the same coverage and prime assumptions this suffices for pointwise **$T1$**. The comparison scale $p^2$ in (B) is the number of input pairs. A power saving measured from the ambient $p^3$ would be vacuous. Constant translate repairs preserve (B) after changing $C$, since any new heavy target lies in a translate of one of the old exceptional sets.

Here are the changes to the proof. On the pure-pair matching event, a stage pair target has at most $2kC$ ordered representations unless an exceptional last-row target occurs. There are at most $|\Gamma|^{2(d-1)}p^{2-\delta}\le p^{2d-\delta+o(1)}$ such stage targets: fix the two parents and the exceptional child sum. In the integer lift the constant number of carry/correction patterns multiplies this count by a constant. For a fixed pattern a group target gives at most constantly many integers in the stage range (the incoming carries give the target digits, the residue correction and height give the integer). Mixed pairs already have bounded multiplicity. Summing geometrically over the previous stages, old integer pair sums above a fixed weight threshold occupy at most $p^{2d-\delta+o(1)}$ residues. In aggregating weights at a residue there are only constantly many integer lifts, so the threshold can again be increased by a constant.

In the two-old test, light weights cost $O(F(p)+D_p^{\rm geom})$. For the heavy support, the singleton-parent terminal mean is now $p^{-\min(\delta,1/4)+o(1)}$, including padding. The singleton maximum costs $O_d(1)$. The exceptional-parent argument still costs $O_d(D_p^{\rm geom})$. Multiplying by the maximum old weight $O_d(1+S_p^*)$ gives $(\log p)^{o(1)}$ for the whole heavy part.

In the two-new test split the child pairs at the last row according to whether the adjusted pair-sum target is exceptional. On the global matching event the light part in a terminal group is at most $2kC$, by applying the matching count at its fixed full pair target. Truncate at this bound for the tail argument. For the heavy part, in the last row replace the ordinary mean $|\Gamma|^2/p^3$ by at most $S_p p^{2-\delta}/p^3$. This saves $p^{-\delta+o(1)}$ since coverage implies $|\Gamma|\ge p$. Earlier conditional means are unchanged by linearity, even at a repeated parent. The terminal heavy groups can be truncated at $2kS_p$ as before, and have bounded colouring degree. Their small-mean maximum is $O_d(S_p)$. The light part costs $O_d(F(p))$. Pure triples have cost $T_p^d=(\log p)^{o(1)}$. This proves the claim. No estimate (B) for an infinite covering subgroup sequence is inferred from the samples.


## 5. Multiplicative subgroups and an alteration
For $H\subset\mathbb F_{p^3}^{\times}$ of order $q$, normalize an ordered tuple by its first coordinate. For nonzero targets the count is constant on each $H$-orbit. The histogram of $(1+x+y)^q$, $x,y\in H$, gives the exact triple count **per target** in a nonzero orbit. The zero bin must be multiplied by $q$. For pairs use $(1+x)^q$. Consequently $R_3(0)=q R_2(-1)$, and if the zero peak is nonzero it is at least $q$. A nonzero missing orbit costs $q$ targets. If zero alone is missing, adjoining zero gives a particularly cheap exact repair:
$$
 R_{3,H\cup\{0\}}(v)=R_{3,H}(v)+3R_{2,H}(v)+3\,1_H(v)+1_{\{0\}}(v).
$$
A constant cap at the original zero is not needed if zero was simply missing.

To extend the example at 109 I took **all** primes $11\le p\le449$ with a prime divisor $4p\le q\le6p$ of $p^2+p+1$. The size window and prime-order restriction define this scan. Different windows give different evidence.

| $p$ | $q$ | Holes | $R_3(0)$ | $\max R_3$ | $\max R_2$ | Plane |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 61 | 0 | 366 | 366 | 6 | 13 |
| 83 | 367 | 0 | 2,202 | 2,202 | 6 | 12 |
| 109 | 571 | 1 | 0 | 267 | 6 | 19 |
| 251 | 1,471 | 0 | 35,304 | 35,304 | 24 | 21 |
| 257 | 1,087 | 4,348 | 6,522 | 6,522 | 6 | 18 |
| 397 | 1,699 | 1,699 | 10,194 | 10,194 | 6 | 18 |
| 449 | 2,083 | 0 | 12,498 | 12,498 | 6 | 16 |

For the pair-tail test (B) with threshold six, six of the seven subgroups had no exceptional targets. At 251 there were exactly 2,942, or two nonzero orbits. This finite pair profile coexists with the large zero-triple spike.

At 109 the mean ordered nonzero count is $571^3/(109^3-1)=143.7571$. A maximum of 267 must be interpreted at this density. After adjoining zero all $109^3=1,295,029$ targets are covered. Direct orbit counts give maximum $R_3=267$, maximum $R_2=6$, plane 19, line 3. Finite data establish neither logarithmic divergence of the plane cap nor a subpower-of-log upper bound. The other scan with $2p\le q\le4p$ includes $p=191,q=403$ with 1,494,728 misses and $p=347,q=1327$ with 18,579. One needs the divisor, suitable consecutive prime scales, simultaneous caps including zero, and full or power-saving coverage. In particular $q$ cannot follow an exact fixed rational linear formula $u q=a p+b$ with $a\ne0$ along an unbounded sequence: $q$ would divide the fixed positive integer $b^2-ab+a^2$. [Earlier subgroup scan](../w1_construct/norm_stress.csv) · [Field and orbit counts at 109](counts_109.csv)

**Deleting the zero spike.** For each prime with $R_3(0)>0$, the action of $H$ equalizes the number of zero-triple incidences at each point. Deleting $t$ points destroys at most $3t R_3(0)/q$ ordered zero triples. To eliminate them all requires at least $q/3$ deletions. Thus the sparse-deletion lemma cannot do this job. A larger deletion followed by translate repair is possible in finite samples. At $p=83$ the zero-sum hypergraph had 367 unordered edges. Greedy deletion of high-degree vertices removed 176 of the 367 points. The 191 survivors had $\max R_3=84$ and 74,688 holes. Two additive translates including the original left 124 holes. Three gave a full 572-point set with $\max R_3=918,\ \max R_2=16$, plane 25 and line 5. At $p=13$ the corresponding two-label union covered all targets with maximum 333. A finite union of $k$ translates of the pruned set has $\max R_3\le k^3\max_{v\ne0} R_{3,H}(v)$ regardless of the original zero spike. The remaining asymptotic question for this alteration is control of coverage after deleting a positive fraction, jointly with the nonzero maximum and pair/incidence tests. [Alteration at 83](zero_83.csv) · [Alteration at 13](zero_13.csv)


## 6. The independent random model, alterations and the local lemma
The relevant obstruction is already present before the integer lift. In $G=\mathbb F_p^3$ or $\mathbb Z/p^3$, let $N=p^3$ and include each point independently with probability $\rho=\alpha/p^2$. Write $\lambda=\alpha^3/6$. For $\alpha$ bounded below by a positive constant and $\lambda=O(\log p)$, the one-target hole probability is $\exp(-\lambda+o(1))$, uniformly. For two different targets the joint probability is $\exp(-2\lambda+o(1))$. Thus if $Ne^{-\lambda}\to\infty$, the number of holes is $(1+o_{\Pr}(1))Ne^{-\lambda}$. If $Ne^{-\lambda}\to0$, the first moment gives coverage with high probability. The same transition for modular additive bases is studied by Godbole, Lim, Lyzinski and Triantafillou. The following argument includes the vector group and repeated terms directly. [Sharp threshold paper](https://math.colgate.edu/~integers/n14/n14.pdf) · [Janson inequalities](https://arxiv.org/abs/1406.1248)

For a fixed target there are $(N^2-3N+2)/6$ unordered triples with distinct entries since 2 and 3 are invertible. The $N-1$ double-entry witnesses and one singleton add $O(N\rho^2+\rho)=o(1)$ to the expected witness count. Harris's inequality applied to the decreasing nonoccurrence events gives the product lower bound $\exp(-\lambda+o(1))$, also for two targets by taking both lists. For the matching upper bound apply Janson to the distinct-entry triples alone. For either one list or the union of two, overlapping distinct edges sharing one point number $O(N^3)$. Those sharing two number $O(N^2)$, since two points and a target fix the third. The dependence correction $O(N^3\rho^5+N^2\rho^4)=o(1)$. These uniform *relative* estimates give the stated second moment for the number of holes.

Consequences are quantitative.

- At constant $\alpha$, a positive fraction $e^{-\alpha^3/6}+o_{\Pr}(1)$ is missing. At $\alpha^3=o(\log p)$ there are $p^{3-o(1)}$ holes with high probability. A typical power saving $O(p^{3-\eta})$ requires $\lambda$ at least $(\eta-o(1))\log p$. At full-cover threshold $\lambda\sim\log N$, the mean ordered multiplicity is already $|B|^3/N\sim6\log N$ with high probability. This rules out a typical sublog maximum for that density. For the integer logarithmic baseline under the ordered convention, see [Táfula's extension of Erdős–Tetali](https://arxiv.org/abs/1807.10200).
- In the same density range, pair fibres contain disjoint two-point witnesses apart from the possible diagonal. The expected number of bins with four disjoint selected pairs is $O(N(N\rho^2)^4)=o(1)$. Hence $\max R_2\le7$ with high probability. A line has expected occupancy $p\rho$, and $O(p^4)$ lines give no line with five points with high probability. A plane has expected occupancy $\alpha$. A binomial tail over $O(p^3)$ affine planes gives plane cap $O(F(p))$ even at $\alpha=O((\log p)^{1/3})$. Conversely at constant $\alpha$ the $p$ parallel planes in one direction have independent binomial occupancies. For $t=\lfloor cF(p)\rfloor,\ 0<c<1$, each equals $t$ with probability $p^{-c+o(1)}$ by the binomial formula. Their maximum is at least $t$ with high probability. Thus the raw random row typically fails the proposed subpower-of-log plane estimate, but satisfies the *weaker geometry in (A)*.
- The order of the random triple maximum at the full-cover scale is indeed $O(\log p)$ with high probability. On the preceding pair event each vertex in the successful witness hypergraph for one target has degree at most seven, by removing that vertex from a representation. Many successful edges yield a disjoint matching of at least one twenty-first their number. The probability of a matching of size $t$ is at most $(e(\lambda+o(1))/t)^t$ by summing disjoint witness probabilities. Taking $t=C\log p$ covers all targets, allowing the factor of six for ordering. At constant density the same upper-bound argument gives $O(F(p))$ with holes.
- A simple addition-only repair of a constant-density seed needs $\Omega(p)$ extra points with high probability. Adding $k$ points to $m$ points can supply at most $3k(m+k)^2$ new ordered triples, whereas the seed has $\Theta(p^3)$ holes and $m=\Theta(p)$. Deletions alone cannot close any hole. This is a cost lower bound. A carefully chosen linear-size alteration is still eligible. The finite repairs in §2 demonstrate the distinction.
- In the standard independent membership-variable formulation, every missing-target event reads all point variables. The ordinary symmetric variable-dependency graph is complete, so its sufficient criterion $e\,\Pr(\text{hole})(D+1)\le1$ already needs $\lambda\gtrsim\log N$. A lopsided or resampling argument must also control size and high representation events, or supply a sparse, structured family of witnesses. No such simultaneous argument was found. A high-probability failure or a failed symmetric criterion cannot exclude all exceptional sets, alterations, or local-lemma constructions.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 check_witness.py 41
```
