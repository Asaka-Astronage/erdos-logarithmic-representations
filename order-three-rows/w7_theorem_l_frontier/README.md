# Order two and the integer transfer to order three

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note.

11 December 2026. All representations are ordered, with repetitions allowed. Write $g(x)=\log x/\log\log x$ for large $x$, $r_{A,h}=1_A^{*h}$, and $K_h(A;X)=\max_{0\le n\le X}r_{A,h}(n)$. Small arguments in asymptotic envelopes can be absorbed in a constant.

**Order two.** The rate $g$ is sharp for the finite selection lemma that handles every old set of the prescribed cardinality. Independent terminal shifts also force peaks of this order against the actual preceding stage. Both facts already appear, with distinct quantifiers, in the repository. Below we extend the occupancy argument to the three-plane terminal block used in the published proof, allow variable radix ratios and lifting heights, and give an alteration version of the finite minimax bound. The existence of an exceptional deterministic sequence of tables with $r_2=o(g)$ remains open.

**Order three.** An intact two-basis already has $r_3(n)\gg\sqrt n$ for every sufficiently large $n$. For a thinned two-set construction, the remaining one-third digit factor forces a polynomial pure-triple peak under arbitrary interleaving. This applies even if the two-dimensional factor is scrambled freely. If both factors are scrambled without restriction, any successful integer core yields, at every prime, an exact cover in three digit coordinates with the same order of triple cap, after a bounded number of translations. The resulting finite problem is weaker than the bounded-incidence row hypothesis of the earlier waves. No unconditional order-three core or basis was obtained.

## 1. Where the rate enters Theorem L
The statement concerns one set of positive integers, all sufficiently large targets and the ordered convolution. The same witness has counting function $\asymp\sqrt x$. The independent-shift and minimax lower bounds are written mathematical results. The repository’s Lean theorem establishes the pointwise upper bound. Claims register, entries 25 and 91 · Statement and thinness · Final Lean statement, line 113

| Part of the proof | Quantity that matters | Source |
|---|---|---|
| A row in $\mathbb F_p^2$ | At most $3p$ points, at most six on a line, at most 18 ordered pairs per sum, every sum attained | Parabolas.lean, lines 52 and 131 |
| Fixed-depth stage | $d=16$ planes, modulus $M=p^{32}$. All tables give $1\le r_{U,2}(v)\le18^{16}$ | Triangular.lean, lines 33–89 |
| Coordinate and prefix selection | The old input has $O(p^{16})$ points. At depth 13, $O(p^3)$ survive at each target and each surviving fiber lies on a line | GoodCoordinates.lean, lines 13–21 · FiniteStage.lean, lines 18–56 |
| Last three planes | Each independent prefix contributes at most six, total conditional mean $O(1)$. One table must work for $p^{32}$ targets | TableCount.lean, line 17 · FiniteStage.lean, lines 60–89 |
| Integer lift | The overflow choices, heights, same-stage bound and mixed-sum conversion cost are absolute constants for fixed $d$ | Digits.lean, lines 38–59 · IntegerStage.lean, lines 10–25 |
| Infinite union | $2p_k\le p_{k+1}\le8p_k$. All earlier stages enter one input. Only boundedly many *largest* stages can occur at any target | StageSequence.lean, line 31 · SequenceBounds.lean, lines 32–69 · TheoremL.lean, lines 59–112 |

Here are the estimates behind the table. For $\omega$ a suitable nonsquare and $\theta=2\omega/(1+\omega)$, the three branches have ordinates $ux^2$, $u\in\{1,\omega,\theta\}$. At fixed horizontal sum $h$, a pair of coefficients $a,b$ gives the vertical values
$$
 (a+b)(x-bh/(a+b))^2+abh^2/(a+b).
$$
The pairs $(1,\omega)$ and $(\theta,\theta)$ have the same constant and opposite square classes for the quadratic coefficient. They cover the field. Each of nine ordered branch pairs gives at most two roots. Given two prefixes their translations are already specified, so the argument iterates. In particular, improving the finite row cap to a smaller fixed number would change a constant. [Hand proof, lines 63–67](../../THEOREM-L.tex)

Reflect the old digit residues $D$ about a target and apply the chosen coordinates. Projection second moments and counts of noncollinear triples control the large and small prefix fibers. Earlier selection steps have a power of $p$ to spare in their concentration exponents. The hand proof treats prefixes successively. The published proof uses blocks ending at $4,7,8,9,11,13,16$, sharing a shift vector over each starting prefix within a block. At a depth-13 prefix, the first nonconstant plane along a line meets its translated three parabolas in at most six points. Each surviving old point passes the last three tests with probability at most $(3/p)^3$. These estimates explain both the individual cap and the mean in the terminal calculation. [Hand proof, lines 18–50](../../THEOREM-L.tex) · Published proof source, lines 293–400

For independent $0\le Y_i\le6$ with $\sum \mathbb EY_i\le\mu$, convexity gives
$$
 \Pr\!\left(\sum Y_i\ge z\right)
 \le \inf_{t\ge0}\exp\{((e^t-1)\mu-tz)/6\}
 \le (e\mu/z)^{z/6}\quad(z>\mu>0).
$$
The full old set has mean budget $\mu=O(1)$. To certify every target by this estimate with a fixed positive mean budget requires $z\log z\gtrsim\log(p^{32})$. If $z=o(g(p))$, the optimized bound is only $p^{-o(1)}$. The Lean budget explicitly takes $t=\log\log p$ and $z=(\mu+204)\log p/t$. Smaller mean at remote stages helps. With $M_i=p_i^{2d}$, the hand proof bounds the entire past through stage $j<k$, against stage $k$, by
$$
 C_d\left(1+\frac{\log M_k}{\log\log M_k+\log(M_k/M_j)}\right).
$$
Thus $M_j\le M_k^\alpha$, fixed $\alpha<1$, costs $O_\alpha(1)$. A single adjacent stage already has enough mass for the terminal loss. The extra $O(\log p)$ nested old sets in the refined argument do not change its order. [Hand proof, (L2)–(L4), lines 46–76](../../THEOREM-L.tex)

For clarity about carries, write $E(e)=\sum [e_i]_p p^i$, $\mathcal D=\{-\sum_{i=1}^{2d-1}\epsilon_i p^i:\epsilon_i=0,1\}$, $C=[E(U)+\mathcal D]_M$ with least residues, and $T=M+C+M\{0,\ldots,L\}$. Then $2T$ covers $[3M,(2L+3)M)$. The row pair gives the desired digit sum, one correction cancels all internal overflows, and the heights supply the quotient. For an upper bound, fix the corrections and incoming carries. They determine one group target, and the old quotient has boundedly many possibilities. Conversely, for old points $P$ of diameter at most $LM$, at every $n$ between $\max P+M$ and $\min P+(L+2)M-1$,
$$
 r_{P,T}(n)=\sum_{a\in P}1_C([n-a]_M).
$$
This interval contains a full period. The right side at $E(v)$ dominates the group convolution of the old digit multiplicities with $1_U$, since a correction on the new summand realizes every group witness. Hence these mixed peaks survive as actual integers of size $\asymp M$ for the original schedule. A common cyclic translation of the labels only permutes the profile. BarrierOne.lean, lines 20–59 · Hand proof of the profile identity


## 2. Sharp barriers with explicit quantifiers
### A. An actual old stage and independent terminal shifts

Here is a version covering both terminal sampling rules. Fix $d>2b$. At the new prime $p$ use a uniform invertible linear change of coordinates (an affine offset is harmless). Up to depth $d-b$ the tables may depend on the coordinates and past. Over each legal prefix independently use a uniform vector in $\mathbb F_p^b$ as the vertical shifts of its final $b$ planes, shared over that prefix’s continuations. The hand proof's independent last row has $b=1$; the published terminal block has $b=3$. This is a statement about sampling those choices, including the uniform coordinates. The formal proof also permits selection of exceptional good choices.

Let $q<p$ be the preceding prime, $Q=p^d$, and $w=q^d$. Take $w$ distinct uncorrected lowest-height old points. They exist because every old table has at least $q^d$ paths, and their diameter is $<q^{2d}<M$. Under encoding at the new prime their residues stay distinct. Dropping the last $b$ planes after a uniform coordinate change identifies a fixed pair with probability $(p^{2b}-1)/(p^{2d}-1)$. The probability of losing more than half the distinct prefixes is therefore $O(wp^{2b-2d})=O(p^{2b-d})$, by counting colliding pairs. Retain one point per old prefix.

The legal new prefix set has at least $p^{d-b}$ members. Averaging old plus new prefixes over the $p^{2(d-b)}$ targets yields a prefix target with at least $w/(2p^{d-b})$ pairs. For this fixed target both the old and new prefixes in these pairs are individually distinct. Take $m=\lfloor w/(2p^{d-b})\rfloor$ pairs. Fix all last $b$ horizontal sums at zero, taking the coefficient-one branch in each plane. The old points and the unshifted new ordinates are now fixed. Their final vertical sums throw $m$ independent uniform balls into $P_0=p^b$ boxes. All choices up to this step were independent of the unexposed terminal vectors.

With a Poisson number of balls of mean $m/2$, the box counts are independent Poisson variables of mean $\lambda=m/(2P_0)$. The probability of missing load $\ell$ in every box is at most
$$
 \exp(-P_0 e^{-\lambda}\lambda^\ell/\ell!).
$$
Monotonicity in the number of balls and $\Pr(\mathrm{Pois}(m/2)\le m)\ge1/2$ give twice this upper bound for fixed $m$. For bounded prime ratios, $\lambda\asymp1$. For each fixed $0<\beta<b$, take $\ell=\lfloor\beta g(p)\rfloor$. The exponent in absolute value is at least $p^{b-\beta+o(1)}$. Geometric growth makes both failure probabilities summable, even conditional on an arbitrary past. Borel–Cantelli, followed by a countable limit in $\beta$, gives load at least $(b-o(1))g(p)$ at every sufficiently late stage almost surely. The common-period identity transports it to one integer; the old subset has diameter $<M$ and $L\ge1$. Since $g(p)\sim g(M)/(2d)$, this is an order-$g(n)$ lower bound. The $b=1$ argument and simultaneous upper/lower selections are already in the repository. Its distance-dependent version gives matching orders even for an individual earlier stage at distance $k-j$. Barrier theorems 2 and 4

**A quantitative alteration test.** In that same exposed slice, for integer thresholds $1\le t=o(g(p))$ at bounded prime ratios, the Poisson expected number of boxes with load $>t$ is $p^{b-o(1)}$, by the single mass at $t+1$. Independent box indicators and the binomial lower-tail bound imply at least half that expectation except with probability $\exp(-p^{b-o(1)})$. The monotone de-Poissonization above applies again. To lower every such box to cap $t$ while preserving the exposed prefixes requires changing at least one of the selected terminal rows or deleting at least one raw witness per overloaded box. The selected rows and old partners are distinct across the whole slice. This gives a lower bound of $p^{b-o(1)}$ edits to this sample. A more extensive redesign or an atypical initial sample is still possible.

### B. Deterministic minimax for old sets specified only by size

Let $\mathcal U_p$ consist of all admissible triangular tables, their affine images, and the allowed choices of three coefficients, with fixed $d=16$. In $V=\mathbb F_p^{2d}$, $Q=p^d$,
$$
 \max_{\substack{D\subset V\\ |D|=Q}}\ \min_{U\in\mathcal U_p}
       \|1_D*1_U\|_\infty\asymp_d g(p).
$$
The upper bound is the finite lemma. For the lower bound record translations only at reachable prefixes. There are at most $\sum_{i<d}(3p)^i$ such rows, each with $p$ choices. Coefficients and affine transformations add only $O_d(\log p)$ to the logarithm of the menu size. Thus $\log|\mathcal U_p|=O_d(p^{d-1}\log p)$.

Sample $D_0$ by independent inclusion with probability $1/(2Q)$. For fixed $U,v$, $s=|U|\in[Q,3^dQ]$, the load has law $\mathrm{Bin}(s,1/(2Q))$. The probability of load at least $\ell=\lfloor\beta g(p)\rfloor$, $0<\beta<1$, is at least $p^{-\beta+o(1)}$, uniformly, using the single mass at $\ell$ and $\ell!\le\ell^\ell$. Every underlying point variable occurs in exactly $s$ translated tests. For failure indicators $I_v$ (load $<\ell$), integrate $\prod_v I_v^{1/s}$ over one point variable at a time. Hölder with all exponents $s$, padding with constants where necessary, bounds this by $\prod_v(\mathbb E I_v)^{1/s}$ after all integrations. Thus the probability a fixed $U$ escapes is at most $\exp(-p^{d-\beta+o(1)})$. This dominates the whole menu. With probability at least $1/2$, $|D_0|\le Q$ by Markov. Enlarge a simultaneous witness to size $Q$. This proves the claim for all sufficiently large primes. Original minimax theorem 3 and proof · Finite upper lemma, line 163

The same proof covers deletion of up to $p^{d-\delta}$ new points from each candidate, for fixed $0<\delta\le1$. The extra log menu size is $O_d(p^{d-\delta}\log p)$, and the remaining size is $\gg Q$. Take any $\beta<\delta$. Adding points afterwards can only increase the mixed count. Thus even history-dependent alterations of this size fail on some size-$Q$ input. The adversarial $D$ is chosen before the minimizing table, but it need not be the reduction of an actual past.

This settles deterministic selection, the local lemma, explicit Sidon-like rows and negative dependence **as replacements in the same size-only lemma and menu**. For the natural variable-dependency version of the local lemma, even the bad loads of the one occupancy slice all read the same independent shifts. There are $p^b$ bins and their marginal bad probabilities at an $o(g(p))$ threshold are $p^{-o(1)}$ at bounded prime ratios, too large for the symmetric criterion on this clique. Failure of that criterion alone would prove no impossibility. The minimax theorem supplies the actual deterministic obstruction. In contrast, if $D=U$ the same row has $\|1_D*1_U\|_\infty\le18^d$. This illustrates the importance of the reachable-history restriction. The repository also gives bounded-independence polynomial descriptions at the existing rate, and one reachable history defeating any prescribed polynomial-size menu of next stages over boundedly many recent stages. Neither gives a lower bound for every jointly engineered history. Polynomial table construction · Reachable-history theorem 6

### C. Faster radix and the cost of spanning the gap

Let $M_i=p_i^{2d}$ and allow a different full height interval $0,\ldots,L_i$ at each stage. With fixed $L$, if $M_{k}>2(L+2)M_{k-1}+1$, the open interval from $2(L+2)M_{k-1}$ to $M_k$ contains no representable integers from either side of the jump. All old summands are below $(L+2)M_{k-1}$, and all future summands are at least $M_k$. In particular a schedule $p_{k+1}\asymp p_k^2$ or $\log p_{k+1}\asymp(\log p_k)^2$ fails. The same argument works if it is the moduli $M_i$ that grow at these rates.

**Variable-height barrier.** Fix deterministic $p_{i+1}\ge2p_i$, heights $L_i\ge1$, full corrected stages as above, and the coordinate and terminal sampling of §2A. Almost surely, if their union is a two-basis, its representation function fails $r_2=o(g)$. No upper bound on the prime ratios is assumed here.

*Proof.* Suppose coverage and $r_2(n)=O(g(n))$ both hold; an unbounded ratio $r_2/g$ already suffices. At any residue $c\in C_i$ a single height progression gives $L_i+1$ ordered pairs at $2(M_i+c)+L_iM_i$. Hence $L_i=O(\log((L_i+4)M_i))=O(\log M_i)$, absorbing $\log(L_i+4)=o(L_i)$ when $L_i$ grows. Necessarily
$$
 M_k\le 2\max_{i<k}(L_i+2)M_i+O(1)\ll M_{k-1}\log M_{k-1}.
$$
Indeed $M_k-1$ eventually has an old-old representation. These two necessary conditions are deterministic once the schedule is fixed. If either fails, no choices on that schedule can satisfy both assertions. Otherwise at adjacent primes $q,p$ we have $w/Q=\sqrt{M_{k-1}/M_k}\gg1/\sqrt{\log p}$. In §2A this gives $\lambda\gg1/\sqrt{\log p}$ and $\lambda\le1$. At $\ell=\lfloor\beta g(p)\rfloor$,
$$
 P_0 e^{-\lambda}\lambda^\ell/\ell! \ \ge\ p^{b-3\beta/2+o(1)}.
$$
Every fixed $\beta<2b/3$ works. The old lowest-height subset lies in $[M_{k-1},2M_{k-1})$. We can use the first full period starting at $\max P+M_k$ in the profile identity, regardless of any larger heights. Its targets satisfy $n\asymp M_k$, so the same summability argument gives an actual peak $\gg_d g(n)$ at each sufficiently large stage. This proves the assertion. In particular, polylogarithmic dilution of the old density only changes a constant in the occupancy threshold. ∎

There is also a price for trying to extend the *larger* modulus downward with a fixed number of shifted, periodically lifted copies. For a triangular table, each affine hyperplane contains $O_d(p^{d-1})$ points by fixing the prefix before the last plane on which its defining form is nonzero. Fixing the most significant digit gives such a plane. A periodic copy of its encoding has $O_d(\sqrt M(h/M+1/p))$ points in an interval of length $h$, including after translation. Suppose the old points number at most $C_0\sqrt X$. At $h=\lceil\max(M/p,C_1X)\rceil$, positive-density two-sum coverage in $[1,h]$ needs $\gg\sqrt h$ points in the single basis up to $h$. Take $C_1$ large so the old points provide at most half. Each new copy provides $O(h/\sqrt M)$. Thus the number required is $\gg\min(\sqrt p,\sqrt{M/X})$ along unbounded jumps. Arbitrary thinning of these copies only decreases their supply. Extra moduli between scales constitute a different construction with their own mixed sums. Scale-jump theorem 8, lines 3–32

Changing $d$ to another fixed depth only changes constants. The hand proof even gives $d=7$. If $d$ grows, the existing estimates are nonuniform: the test count is $p^{2d}=M$, and the same-row, carry and full-height costs also depend on $d$. For instance any one height progression has the deterministic peak just proved. Keeping the published tail estimate and summing over all targets still asks for $z\log z\gtrsim\log M$ even at constant mean and individual cap. No dimension-uniform impossibility is inferred for a redesigned lift. [Seven-plane variant](../../THEOREM-L.tex)

### D. The missing deterministic lemma

For the original bounded-ratio, fixed-height architecture there is an exact criterion. Put $P_k=\bigcup_{i<k}T_i$ and $D_k=E_{p_k}^{-1}([P_k]_{M_k})$ as an unweighted set. A choice of stages yields $r_2(n)=o(g(n))$ **if and only if**
$$
 \|1_{D_k}*_{V_k}1_{U_k}\|_\infty=o(g(p_k))\qquad(k\to\infty).
$$
Necessity follows from the lower profile identity for the full past. Its diameter is at most $(L+2)M_{k-1}\le LM_k$, and unweighted residues only lower the count. Sufficiency follows by fixing corrections, carries and old quotient as in §1. Their numbers are uniformly bounded, the same-stage cap is constant, and only boundedly many largest stages contribute at $n$. For each of these $M_k\asymp n$. Coverage holds for every sequence of admissible tables.

Thus a sufficient new lemma would give a nonempty class of initial histories closed under at least one admissible extension at every depth, with mixed cap $\epsilon_k g(p_k)$ and $\epsilon_k\to0$. One tangible stronger condition would be that the re-encoded past lies in $J_k=o(g(p_k))$ translates of the same admissible $U_k$. Then the mixed cap is at most $18^d J_k$, by summing translated self-convolutions. Maintaining this alignment across changing bases is the missing assertion. A universally sharp lower bound for deterministic histories would instead have to show that **every** infinite admissible path violates the displayed little-oh condition. The two lower bounds in §2A–B do not interchange those quantifiers. Selecting a table lexicographically, resampling it, or making one target's shifts a permutation supplies no such invariant. Extending an order-$g$ peak lower bound to every integer two-basis, irrespective of its architecture, would in particular prove the Erdős–Turán unboundedness conjecture.


## 3. What a direct integer transfer must pay
Let $A=B'\cup S$ and use the envelope $K=K_3(A;3X)$. Write $A_X=A\cap[0,X]$, and likewise for other sets. Counting all ordered triples in $A_X^3$ gives
$$
 |A_X|^3\le(3X+1)K,\qquad |(B'+B')\cap[0,X]|\le |B'_X|(|B'_X|+1)/2 .
$$
Thus $r_3=o(\log n)$ implies $|A_X|=o((X\log X)^{1/3})$ and the pair support is at most $X^{2/3+o(1)}$. Positive-density ternary coverage up to $X$ also gives $|A_X|\gg X^{1/3}$. These size restrictions come from the stated cap and coverage.

For a full two-basis $B$, with coverage from $n_0$, $|B_X|^2\ge X-O(1)$. More strongly, at **every** large target
$$
 r_{B,3}(n)=\sum_{b\in B}r_{B,2}(n-b)\ge B(n-n_0)\gg\sqrt n.
$$
A positive-density near-two-basis still gives $\gg\sqrt X$ as a peak below $3X$, by the cube count. If $|B_X|\asymp\sqrt{X\phi(X)}$, averaging alone yields a pure peak $\gg\sqrt X\,\phi(X)^{3/2}$. One fixed $s$ suffices for eventual *coloured* coverage $B+B+S$. For the coloured count $R(n)=\sum_s r_{B,2}(n-s)$ we have $R(n)\ge S(n-n_0)$ and
$$
 \sum_{n\le3X}R(n)\ge |S_X|\,|B_X|^2 .
$$
The resulting mean is $\gg |S_X|\phi(X)$. A coloured cap $K$ forces $|S_X|\ll K/\phi(X)$, which can grow when $K$ grows. For Theorem L, $\phi\asymp1$. Even $S=\{0\}$ leaves all the pure triples in $A$. The example with zero can equally be replaced by any fixed positive translate for coloured coverage.

For a genuinely thinned $B'$, let $T$ count targets of $[0,X]$ covered by $B'+B'+S$. Then $T\le |B'_X|^2 |S_X|$. Covering $\gg X$ this way with a polylogarithmic cap forces **both** $|S_X|,|B'_X|\ge X^{1/3-o(1)}$. A Sidon bound on the pairs alone controls each summand of the coloured convolution; it supplies neither triple control nor mixed coverage. In particular a Sidon set of $\gg p$ integers in $[0,p^2)$ still has a pure triple peak $\gg p$, by the same cube count.

### E. A digit-mask obstruction under arbitrary interleaving

Consider any mixed-radix interval of length $N=\prod_i q_i$, with $q_i\ge2$ and place values $w_i=\prod_{j<i}q_j$. On a set of digit positions $I$, allow all digits and fix the other positions. The containing box is a translate of
$$
 D_I=\left\{\sum_{i\in I}w_i x_i:0\le x_i<q_i\right\},\qquad Q_I=\prod_{i\in I}q_i .
$$
In ordinary integers,
$$
 |3D_I|\le\prod_{i\in I}(3q_i-2)\le Q_I^2 .
$$
Record the *raw* digit sums before carrying. Each lies between zero and $3(q_i-1)$. Carry collisions can only reduce the number of distinct outputs, and $3q-2\le q^2$ for $q\ge2$. This proof permits arbitrarily many runs of digits in arbitrary order. It also works after any common change of place weights, with the same upper bound.

Suppose $B'_N,S_N\subset[0,N]$, $K=K_3(A;3N)$, and $S_N$ lies in the union of $J$ translated digit boxes, possibly with different masks or weights, each of capacity at most $Q$. Any subset of size $s_j$ in box $j$ has $s_j^3\le K Q^2$, by its pure triples. Assign points in overlaps once. It follows that
$$
 T\le |B'_N|^2 |S_N|\le (3N+1)^{2/3}\,J Q^{2/3} K.
$$
For $T\ge cN$, $Q\le N^{1/3+o(1)}$ and $J=N^{o(1)}$, this forces $K\ge N^{1/9-o(1)}$. If the intended $|B'_N|\le N^{1/3+o(1)}$ is imposed directly, some box contains $N^{1/3-o(1)}$ points of $S$. Its **pure** triple peak is at least $N^{1/3-o(1)}$. The same argument applies at arbitrarily large scales, so finite initial targets cannot account for the peaks. Translations of whole blocks and subpower numbers of shifts or masks are included. For a positive-density coloured construction no assumption on the internal organization of $B'$ was used.

There is an uncoloured consequence if these mask hypotheses hold for every large $N$. Under a polylogarithmic triple cap the same inequalities give $|S_N|\le N^{2/9+o(1)}$ and $|A_N|\le N^{1/3+o(1)}$. At most $3|S_N||A_N|^2\le N^{8/9+o(1)}$ targets through $N$ can use even one element of $S$. Therefore, if $3A$ has $O(N^a)$ holes for some $a<1$, **$3B'$ already has a power saving in its holes**, with any exponent greater than $\max(a,8/9)$ and less than one. It inherits the triple cap by inclusion. In the the multiple-tiling regime the masked third factor can be removed entirely before completion. This covers the possibility that a different colour pattern did most of the covering.

For the three disjoint digit axes the coloured sums cover by construction. For a contiguous one-third factor of length $p$ at $N=p^3$, its $p^3$ triples have only $3p-2$ raw integer sums, giving peak $\gg p^2$. If the two-dimensional factor is contained in $[0,p^2)$ and has $\gg p$ points, its pure triples separately give $\gg p$. After arbitrary interleaving, a two-thirds-digit box itself can have a much larger three-sum support; the one-third factor proves the obstruction without assuming its partner stays in a short interval. For example in binary positions $3j,3j+1$, the full two-bit block has raw triple sums $0,\ldots,9$ in base eight, enough for all base-eight target digits. In contrast, an unthinned one-third mask of $k$ binary positions has at least $3^k$ ordered triples at the target $\sum_{i\in I} w_i$, by selecting one of the three slots for the 1 independently at each position.

A quantitative version also applies to height functions. Given an injective lift $\iota:D\to A$, suppose every base three-sum has at most $H$ different image three-sums among its witnesses. Then $|3\iota(D)|\le H|3D|$, so $K\ge |D|^3/(H|3D|)$ when the image is below $N$. This comparison works between groups as well. A row with $\asymp p$ points in $\mathbb F_p^2$ needs $H\gg p/K$ for its own triples. Affine embeddings into a plane give $H=1$ in vector coordinates; encoding three vector coordinates as integers gives at most 27 raw overflow choices per vector target. Bounded numbers of offsets or heights per whole stage change these by constants. A nonlinear height taking many different sums *for the same base sum* is a genuine extra constraint on a proposed escape.

Even without a digit mask there is a stronger obstruction for exact constant **coloured** multiplicity modulo $p^3$. The three binary mask polynomials have product vanishing at a primitive $p^3$-rd root. One is divisible by $1+x^{p^2}+\cdots+x^{(p-1)p^2}$. With representatives below $p^3$, its quotient has degree below $p^2$, hence that binary mask contains a whole coset of $p^2\mathbb Z/p^3$. Its pure cyclic peak is at least $p^2$, hence its ordinary peak on the representatives is at least $p^2/3$ by the three possible integer lifts. This applies also if two coloured factors coincide. Variable multiplicity or coverage with sparse holes does not imply the polynomial identity. [the preceding cyclic proof](../w3_noncurve_weak/README.md) · [the multiple-tiling vector multiple-tiling theorem](../w6_exp_moment_rows/README.md)

### F. Independent thinning of an arbitrary prescribed parent

There is a separate obstruction even when both colours contribute in all four possible triple types. Fix a deterministic $S_N\subset[0,N]$. Independently retain points of any prescribed parent outside $S_N$ with individual probabilities $p_i\le q<1$, with fixed $q$, obtaining $T_N$. The parent can be a Theorem L basis. Write $s=|S_N|$, $m=\sum p_i$, $J=[1,N]\setminus3S_N$. If
$$
 |J|\gg N,\qquad (s+m+1)^3=o(N\log N),
$$
then with probability tending to one $3(S_N\cup T_N)$ leaves $N^{1-o(1)}$ holes through $N$. Along dyadic $N$ this holds eventually almost surely whenever the samples form part of a common probability space satisfying the hypotheses uniformly. In particular it precludes $O(N^a)$ holes for any fixed $a<1$. Parent points retained deterministically can be included in $S_N$.

*Proof.* For $n\in J$ list the distinct sets of random indices whose joint inclusion would witness a triple at $n$; use one event per support, accounting for repeated summands. Every such support is nonempty, so its probability $u$ is at most $q$. Let $\lambda_n$ be the sum of these probabilities. The absence events are decreasing events in independent Bernoulli variables. Harris's inequality gives $\Pr(n\text{ missed})\ge\prod(1-u)\ge\exp(-C_q\lambda_n)$. The correlation inequality follows by induction on the variables, using that two monotone functions of one Bernoulli variable have nonnegative covariance. Counting all ordered triples bounds $\sum_{n\in J}\lambda_n\le\mathbb E(s+|T_N|)^3=O((s+m+1)^3)$, by expanding factorial moments. Jensen now bounds the expected number of holes below by
$$
 |J|\exp\{-O_q((s+m+1)^3/|J|)\}=N^{1-o(1)} .
$$
Resampling index $i$ changes the hole count only when the two Bernoulli outcomes differ. Then at most $O((s+|T_{-i}|+1)^2)$ targets change, including triples with two or three copies of $i$. The other choices are independent of this resampling. The independent-coordinate variance inequality bounds the variance by half the sum of the expected squared resampling differences (equivalently apply the coordinate-exposure martingale). The variance is at most $O(m(s+m+1)^4)=N^{5/3+o(1)}$, again by factorial moments. Chebyshev gives failure probability $N^{-1/3+o(1)}$ for retaining half the expectation. These probabilities sum along dyadic scales. ∎

For instance, uniformly thinning a $\Theta(\sqrt N)$-point prefix at retention $\asymp N^{-1/6}$ gives $m\asymp N^{1/3}$. A deterministic $O(N^{1/3})$-point third factor missing a positive fraction with its pure triples falls under this proof; the expected number of final holes is then $\gg N$. Enlarging $s+m$ so that its cube is $\gtrsim N\log N$ on a subsequence makes the triple-count average itself logarithmic with high probability there: the retained size concentrates at $m$ when $m\to\infty$, and a dominant deterministic $s$ needs no concentration. A deterministic $S$ already covering almost all targets, dependent joint selection, and adaptive thinning of the original parent are distinct cases. the multiple-tiling gives further results for regular independent parents and their fixed-cap subcores. [the multiple-tiling, Theorems 1 and 1b](../w6_global_gap/README.md)

### G. What unrestricted scrambling would have to construct

There is a carry reduction even for a stage with no linearity, digit mask, or finite-field definition. Set $M=p^3$ and let $\pi:[0,M)\to V=\mathbb F_p^3$ be the three ordinary base-$p$ digits, least significant first. For any $A\subset\mathbb N_0$, set $E=A\cap[0,M)$, $K=K_3(A;3M)$, and
$$
 D=\pi(E),\qquad W=\{(0,i,j):0\le i,j\le2\},\qquad \Gamma=D+W\subset V .
$$
Then
$$
 |V\setminus3\Gamma|\le |[0,M)\setminus3A|,\quad
 \|r^V_{\Gamma,3}\|_\infty\le 27\cdot9^3 K,\quad
 |\Gamma|\le9(3MK+K)^{1/3}.
$$
Indeed, in an actual integer sum $a+b+c=n<M$ all three summands are in $E$; the two internal incoming carries are in $\{0,1,2\}$. Adding their vector to one digit summand realizes $\pi(n)$. This also preserves a specified successful colour pattern, for example by making the correction on the third colour alone. Conversely fix a vector target $v$ for raw $D$-triples. The three raw column totals are $[v_i]_p+p u_i$, $0\le u_i\le2$. Thus the integer totals take at most 27 values, and $\pi$ is injective on $E$. There are at most $9^3$ shift triples in $\Gamma$. The size estimate is the cube bound from §3.

Consequently an integer core as requested would give, for **every sufficiently large prime**, a row with $O(p^{3a})$ holes, maximum $o(\log p/(\log\log p)^2)$, and size $O(p K^{1/3})$. Passing from pointwise little-oh to the running maximum uses that the comparison function eventually increases to infinity. A full integer three-basis with $r_3=o(\log n)$ would even give full finite coverage with $o(\log p)$ cap: adjoin a fixed initial interval including zero to cover the finitely many exceptions first. For any fixed $a_0\in A$, $r_{A,2}(t)\le r_{A,3}(t+a_0)$, so the finitely many shifted pair counts introduced by this addition preserve the asymptotic cap.

**Power-saving holes give exact finite coverage at constant cost.** In a finite abelian group of order $M$, let $h_0$ targets be missing from $3\Gamma$. Choose $J$ independent uniform translations $t_1,\ldots,t_J$. For any $v$, the probability that $v$ lies outside every $3\Gamma+t_i$ is $(h_0/M)^J$. When $h_0=O(M^a)$, fix an integer $J>1/(1-a)$. The expected total of such misses is $O(M^{1-J(1-a)})<1$ for large $M$. Fix a choice with none and put $\widetilde\Gamma=\Gamma\cup\bigcup_i(\Gamma+t_i)$. Since $3\widetilde\Gamma$ contains each $3\Gamma+t_i$ by translating one summand, it is the whole group. Expanding by the three translation labels gives
$$
 |\widetilde\Gamma|\le(J+1)|\Gamma|,\qquad
 \|r_{\widetilde\Gamma,3}\|_\infty\le(J+1)^3\|r_{\Gamma,3}\|_\infty .
$$
The same argument translates only the third colour when the nearly covering pattern was $B'+B'+S$. Applied to the digit reduction, the stated integer core therefore implies **full** three-cover rows in $\mathbb F_p^3$ at every large prime, with maximum $o(\log p/(\log\log p)^2)$ and $O_a(p K^{1/3})$ points. Only a bounded number of labels is needed on one finite scale. The global the multiple-tiling construction must also count representations using labels from different scales.

There is a converse at the scale of **one integer interval**. Given $\Gamma\subset V$ missing $h_0$ targets in $3\Gamma$ and with ordered cap $K_0$, encode it in $[0,M)$. Form $C=[E_p(\Gamma)-\{i p+j p^2:0\le i,j\le2\}]_M$, where $E_p=\pi^{-1}$, and $T=M+C+M\{0,1,2\}$. For $5M\le n<10M$, choose a vector witness for $\pi([n]_M)$ whenever one exists. One correction cancels the raw digit overflows modulo $M$. The sum of corrected representatives is then $[n]_M+tM$, $0\le t\le2$. The needed height sum $\lfloor n/M\rfloor-3-t$ is in $[0,6]$. Thus this interval has at most $5h_0$ holes. Fixing the three corrections, reducing the corrected target modulo $M$, and then fixing the two incoming carries gives one vector target for the three original points. Allowing all height choices gives $\|r_{T,3}\|_\infty\le9^4 3^3 K_0$. This explains the local equivalence up to constants without a linearity assumption.

The strong row hypothesis (3) requires full coverage, $O(p)$ points, and uniform constant bounds on both the triple cap and affine-plane intersections. Its pair cap follows by fixing a third summand. For example the elementary estimate for a plane $H$ is only $|\Gamma\cap H|^3\le p^2\|r^V_{\Gamma,3}\|_\infty$, since the three-sums lie in one plane. Also, gluing independently chosen integer intervals requires estimates on every mixed old/new triple. In particular both an old pair plus a new point and an old point plus a new pair occur, with old pair multiplicities retained. The general-order proof gives that conditional bookkeeping and a density-one variant, with no power-saving exceptional-set guarantee in the latter. This is the precise sense in which an unconstrained $2+1$ construction returns to a weak ternary covering problem. Existing barriers for special finite-field row families cannot prove an impossibility for every integer construction. [General-order proof, §§4–8](../../ORDER-H.md) · [the preceding weak-row hypotheses](../w3_noncurve_weak/README.md) · Project graveyard

For a possible direct integer transfer a construction must keep $r_{B',3}, r_{B',B',S}, r_{B',S,S}, r_{S,3}$ below the target envelope on all scales, including across stages, while the union of their supports misses $O(X^a)$ integers. These four conditions on maxima are equivalent up to constants to the uncoloured cap, since their ordered colour permutations sum to an upper bound and each is separately dominated by the uncoloured count. A low peak for an $h=2$ parent provides no estimate on this combined requirement. The the multiple-tiling completion theorem needs $r_{C,3}\le f$ for a nondecreasing envelope and costs $O((1+\log\log n)^2 f(n))$. Our obstructions concern production of that input. [the multiple-tiling, Theorem 4, lines 251–261](../w6_global_gap/README.md)


## 4. Prior art checked through 11 December 2026
- The public Theorem L preprint is Asaka Astronage, Hexagon 2612.00888v1, posted 9 December (PDF dated 4 December). Its pointwise result and its minimal-basis variant have the same rate. The author links the formal verification of the pointwise theorem and thinness. The order-two logarithmic upper bound goes back to Erdős in 1954; Erdős–Tetali's 1990 theorem obtains two-sided logarithmic bounds for strictly increasing summands in each fixed order. Both are existence theorems. [December preprint](https://hexagonmath.org/2612.00888v1) · [Erdős's 1956 paper, p. 132](https://www.renyi.hu/~p_erdos/1956-17.pdf) · [Erdős–Tetali](https://doi.org/10.1002/rsa.3240010302)
- Kuang and Wang's Theorem 1.4 attains an increasing $O(\log\log n)$ comparison function within an error of one outside $O(X^{15/16}(\log\log X)^2)$ exceptions. That exceptional set is small enough to matter for coverage questions, but the theorem does not bound the pointwise peak there. Jain–Pham–Sawhney–Zakharov give an explicit economical basis with $n^{o(1)}$ representations. Their digit-count estimate is a different quantity. [Kuang–Wang, Theorem 1.4](https://arxiv.org/html/2607.16613v1) · [Jain et al.](https://arxiv.org/abs/2405.08650)
- Ruzsa's Problem 2.8 asks for pointwise **two-sided** comparisons with $g(n)$. Theorem L supplies the upper side. Ruzsa's mean-square constructions and finite cyclic bounded-representation bases likewise do not settle the all-target integer maximum. Táfula's independent-inclusion results do not assert a universal lower bound for dependent tables. [Ruzsa, pp. 77–78 of the Orsay volume](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf) · [Táfula](https://arxiv.org/abs/2405.01530) · Local original-source audit
- A 3 December public research note on problem 28 describes a thin-basis construction with positive finite $\limsup r(n)/g(n)$; a separate entry gives a restricted lower-bound claim for subbases of a specified random host. These are the poster's claims and neither gives a smaller envelope. Searches for December preprints and for sublogarithmic order-two and order-three bases found no verified all-target $o(g)$ order-two improvement or unconditional sublogarithmic order-three basis. The search cannot certify priority or nonexistence. [Author's dated problem-28 notes](https://solveopenproblems.com/p/erdos-28) · [December preprint and bibliography](https://hexagonmath.org/2612.00888v1)


## 5. Exact finite checks
For the terminal occupancy test we counted all assignments of labelled balls by an integer recurrence. With cap $t$, $a_0(j)=1_{j=0}$ and $a_i(j)=\sum_{u=0}^{\min(t,j)}\binom ju a_{i-1}(j-u)$. Thus $a_p(m)/p^m$ is the probability of maximum load at most $t$. Below $m_d=\lfloor p/\sqrt{\log p}\rfloor$ models the dilution in §2C. Probabilities are rounded only for display. The test concerns the exposed slice; it does not simulate an infinite basis.

| Boxes | Dilute balls | Peak ≤2, $p$ balls | Peak ≤4, $p$ balls | Peak ≤2, dilute |
|---:|---:|---:|---:|---:|
| 11 | 7 | 0.351794 | 0.980278 | 0.785206 |
| 31 | 16 | 0.0329568 | 0.910732 | 0.624173 |
| 61 | 30 | 0.000939561 | 0.813286 | 0.417905 |
| 127 | 57 | 3.74089e−7 | 0.633412 | 0.233029 |
| 257 | 109 | 7.51047e−14 | 0.386949 | 0.077193 |

The digit-mask check ranges over **all** choices of $k$ free binary positions among $3k$, with all other positions zero. For each mask we compute the ordinary ordered three-sum maximum of the one-third factor, then report its range across masks.

| Total bits | Masks | Smallest peak over masks | Largest peak over masks | Largest support |
|---:|---:|---:|---:|---:|
| 3 | 3 | 3 | 3 | 4 |
| 6 | 15 | 9 | 12 | 16 |
| 9 | 84 | 27 | 48 | 64 |
| 12 | 495 | 81 | 192 | 256 |

The two-plane test takes the actual three-parabola row in the low two base-$p$ digits, corrects by $0,-p$ modulo $p^2$ to obtain $B$, and puts $S=\{p^2t:0\le t<p\}$ in the high digit. The coloured hole column is cyclic modulo $p^3$. The two peak columns count ordinary integer sums on the chosen representatives.

| $p$ | $\#B$ | Coloured holes | Peak $B+B+B$ | Peak $S+S+S$ |
|---:|---:|---:|---:|---:|
| 11 | 56 | 0 | 1227 | 91 |
| 17 | 90 | 0 | 2229 | 217 |
| 31 | 176 | 0 | 4710 | 721 |
| 61 | 354 | 0 | 9573 | 2791 |

The script also checks the coverage inclusion and cap in §3G for all 256 subsets of $[0,8)$ at $p=2$ and three further examples at $p=5$. These finite counts illustrate the distinctions between coloured and pure triples and test the carry signs. The asymptotic conclusions above use the proofs. Reproduce from the repository root with the command below. [Exact counting script](checks.py)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
```
