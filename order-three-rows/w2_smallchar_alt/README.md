# Small-characteristic rows and the integer lift

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note.

**The finite-field lemma extends. The proposed integer lift fails.** Over $q=p_0^k$, $p_0=5,7$, §§1–4 of the order-h lift give the same mixed bound with $q$ as the field size. In §5, a single table point generates enough carry corrections to force some integer $n\asymp q^{3d}$ to have at least $7^{3dk-1}/3$ ordered representations. This holds for every nonempty table, including one with perfect group coverage.

**There are exact finite rows at all three requested sizes.** Five explicitly weighted moment curves cover every target at $q=25,49,125$. Applying Frobenius in two ambient coordinates gives an inseparable sum map with the same complete coverage. At $q=125$ the transformed union has 621 points, ordered triple maximum 246, largest plane intersection 18, and zero holes. The size, triple bound and plane bound admit proofs uniform in $k$ for this family. Coverage as $k\to\infty$ remains open here, independently of the integer obstruction.

## 1. Audit of the lifting proof
Write $F=\mathbb F_q,\ H=F^3,\ V=H^d$, with $d$ fixed. Constants below are independent of $k$. A row satisfies $|\Gamma|\le Kq,\ \max_v R_3(\Gamma;v)\le K$ and $|\Gamma\cap\Pi|\le K$ for every affine $F$-plane. All representation counts use ordered slots and allow repetition. [Original proof, §§1–6](../../ORDER-H.md) · [Previous audit, §§1–2](../w1_review/README.md)

### §1. From a power-saving deficit to full row coverage

Suppose $|H\setminus3\Gamma|\le Cq^{3-\eta}$ with fixed $\eta>0$. Adjoin $J>3/\eta$ independent uniform translates of $\Gamma$ to the original row. For each $t_i$, $3\Gamma+t_i$ lies in the new triple sum by translating one slot. The probability a prescribed target misses all these images is at most $(Cq^{-\eta})^J$. The expected number of holes is $o(1)$, so some choice covers $H$ for all sufficiently large $q$ where the hypothesis holds. Size and plane constants increase by at most $J+1$. Summing over ordered choices of translate gives the triple constant $(J+1)^3K$, including mixed translates and overlaps. In what follows absorb these changes in $K$. Consecutive degrees give $q_{k+1}/q_k=p_0$. An arbitrary infinite subsequence of good degrees need not have bounded gaps.

### §2. Triangular table

Use independent uniform shifts in $H$ at every prefix and an independent uniform $G\in GL_{3d}(F)$. With $U=G^{-1}T_d$, $|U|=|\Gamma|^d$. After fixing the parent tuple, the next equation is a row sum at a prescribed target, with each parent's shift subtracted with its multiplicity. Every full triple target has at least one continuation per row when $3\Gamma=H$, and at most $K$. Thus $3U=V$ and $\max R_3(U)\le K^d$. Appending fixed row points injects lower-order point fibres into triple fibres. The upper bounds work without coverage.

### §§3.1–4. Mixed sums and the field of the planes

For $b=1,2$ new slots put $a=3-b$, and let $D\subset V$ be a fixed set of distinct old sums with $|D|\le C_0q^{ad}$. The conclusion, simultaneously for all targets and a fixed number of such tests with probability $1-o(1)$, is
$$
 \max_v Z_b(v)\ll \log q/\log\log q,\qquad
 \max_v Z_b(v)=O(1)\quad\text{if } |D|\le C_0q^{ad-1}.
$$
Here are the estimates that make the change of field valid. For example, $d=600$ suffices for $b=2$ and the shorter recursive call below.

1. **Random projection.** Pad $D$ to $w=\max(|D|,\lceil q^{ad-1/4}\rceil)$. Put $n_0=3d$. For $r$ independent differences the probability that $P_iG$ kills all of them is zero if $r>n_0-3i$, and otherwise equals
   $$
   \prod_{j=0}^{r-1}\frac{q^{n_0-3i}-q^j}{q^{n_0}-q^j}\le q^{-3ir}.
   $$
   This follows by exposing an ordered independent image tuple. For $r=1$, expanding the squared deviations of the fibre sizes about $w/q^{3i}$ gives expected sum at most $w$. With failure probability $O(q^{-2})$, their largest deviation is at most $q\sqrt w$, absorbed by the mean for $i\le I=16$. For $r=12$, a fibre of size $B>2q^r$ contains $\gg B^{r+1}$ affinely independent ordered tuples, by successive exclusion of their affine spans. Their expected total is at most $w^{r+1}q^{-3ir}$. At threshold a sufficiently large multiple of $wq^{-5i/2}+q^{13}$, Markov bounds failure by $O(q^{[3-(r+1)/2]i})$. These prove both maximum-fibre bounds (4).
2. **Prefix mass and dependencies.** Write $X_i^j$ for the number of solutions at a given target prefix, counting full old labels. For $1\le j\le b$ put $L_i^j=wq^{-(3-j)i}+q^{13+j}$. The first 16 rows satisfy $X_i^j\ll L_i^j$ by the initial fibre bound times $|T_i|^j$. Given a previous solution, its child count $Y$ is in $[0,K]$. At least one fresh uniform shift has multiplicity in $\{1,\ldots,j\}$, invertible in characteristic 5 or 7. Hence $\mathbb EY=|\Gamma|^j/q^3$, also for repeated parents. Colour the shared-parent graph in at most $\chi=1+j^2\max X_{i-1}^{j-1}$ colours, taking the maximum fibre size for $j-1=0$. Each colour uses disjoint shifts. For $\mu=\sum\mathbb EY$, Hölder across colours and the exponential chord on $[0,K]$ give
   $$
   \mathbb E e^{\lambda\sum Y/(K\chi)}
   \le \exp((e^\lambda-1)\mu/(K\chi)).
   $$
   Inductively $\mu\ll L_i^j$. For $i>16$, the ratio of the main term of $L_i^j$ to that in the bound for $\chi$ is $q^{i-2}$ for $j=2$ and $q^{i/2-5/2}$ for $j=1$. The floor terms have ratio $q$. Thus $L_i^j/\chi\gg q$. Taking $\lambda=1$ and a large stage-dependent constant gives failure $\exp(-\Omega(q))$, summable over $O_d(q^{3d})$ targets and levels. This proves (5).
3. **Terminal geometry.** Set $s=32,\ l=d-s$. For $b=1$, the expected number of affinely independent four-tuples in one prefix fibre is $O(q^{8d-9l})=o(1)$, summed over all fibres. Thus each fibre has affine dimension at most two **over $F$**. It may contain many more than three points. Its image under each next-row projection, after reflection and translation, lies in an affine $F$-plane or a smaller subspace. There are at most $K$ row choices and at most $K^s$ completions for a fixed parent group. At full depth the new labels determine the old point. For $b=2$, the expected count of distinct colliding old pairs is $O(q^{2d-3l})=o(1)$. The old point is then unique for each reached parent pair, and only a pointwise pair-sum bound is needed. There is no prime-subfield hyperplane test.
4. **Terminal dependence and tails.** Group by distinct ordered new parent tuples. At $b=1$ distinct groups use independent subtrees. At $b=2$, fix a parent and its position. The remaining distinct possibilities satisfy the $b=1$ problem at depth $l$ on the distinct projected old labels. Write $P_lG=HJ$ in law for a uniform surjection $J$ and an independent uniform target automorphism $H$. Given $J$, its image set $JD$ has size $O(q^d)\le O(q^{2l-1})$. The small-set conclusion already proved for $b=1$ bounds the number of neighbours uniformly, with high probability. Intersect this event with the preceding good events before conditioning. The terminal mass bound $X_l^b\ll wq^{-al}$ follows since $as>13+b+1/4$. Counting full old labels for the mean and taking expectations one fresh row at a time gives $\mu\le X_l^b(|\Gamma|^b/q^3)^s\ll w/q^{ad}$. Bounded colour count and group bound $B=K^s$ give the tail $(e\mu/z)^{z/(B\chi)}$ for $z>\mu$. With $\mu=O(1)$ choose $z=C'\log q/\log\log q$. With the small-set hypothesis the padding gives $\mu=O(q^{-1/4})$, so a sufficiently large constant $z$ works. In either case the union bound over $q^{3d}$ targets tends to zero.

### §§5–6. A lower bound for the actual integer representation function

Fix a prime-field basis for each extension coordinate. Let $m=3dk,\ P=p_0,\ M=P^m=q^{3d}$, and let $E$ encode these $m$ digits. In a group triple summing to $v$, raw integer sums of the digits are $[v_j]_P+P c_{j+1}$ with $0\le c_{j+1}\le2$. Modulo $M$, the correction $-\sum_{i=1}^{m-1} c_i P^i$ on one summand cancels the discrepancy. As in (8), three corrected labels sum to the desired residue plus $jM$, $0\le j\le2$, and heights from $0$ through $L$ cover $5M\le n<(3(L+1)+1)M$. Consecutive $M_k$ have ratio $P^{3d}$, so fixed $L$ with $5P^{3d}\le3(L+1)+1$ connects those intervals. **The forward coverage calculation works.**

For the upper bound, fix any one $u\in U$ and write $e=E(u)$. Already at height zero the stage contains all the integers
$$
 M+[e-\textstyle\sum_{i=1}^{m-1} c_iP^i]_M,\qquad (c_1,\ldots,c_{m-1})\in\{0,1,2\}^{m-1}.
$$
These $3^{m-1}$ points are distinct by uniqueness of base-$P$ expansion. In each digit choose the three correction coefficients to sum to 3. The seven ordered choices are $(1,1,1)$ and the six permutations of $(0,1,2)$. Across digits this gives $7^{m-1}$ **distinct ordered triples of integers**, all of the same sum modulo $M$. Their actual sums lie in $[3M,6M)$, which contains just three lifts of each residue. Consequently some $n$ there satisfies
$$
 r_{S,3}(n)\ \ge\ \lceil 7^{m-1}/3\rceil .
$$
Since $\log n\asymp m$ for fixed $P$, even one nonempty table at each stage violates T1 for arbitrarily large $n$. The same two-slot argument with digit pairs summing to 2 gives $\max r_{S,2}\ge 3^{m-1}/2$.

Other uses of fixed dimension now fail as well. A single corrected point already gives $|S|\ge3^{3dk-1}$, exceeding $O(q^d)$ for $P=5,7$. Thus the old-support estimate used to supply §3 is lost. In (9) an old residue still has $O_L(1)$ integer lifts, but specifying corrections for each new slot and incoming carries no longer costs $O_{d,L}(1)$. The fixed number of candidate largest stages and the conversion from $\log q$ to $\log n$ in §6 remain valid. Neither stage selection nor the induction on order can remove a peak inside one stage.

There is also a limitation on replacing $E$ by another bijection of the *whole* group with uniformly bounded addition errors. Normalize $E(0)=0$ in $\mathbb Z/M\mathbb Z$ and let $\Delta=\{E(x)+E(y)-E(x+y)\}$. Telescoping along $x,2x,\ldots,Px=0$ expresses $P E(x)$ as a sum of $P-1$ elements of $\Delta$. As $x$ varies this attains $M/P$ residues, giving $|\Delta|^{P-1}\ge M/P$. This leaves room for an encoding adapted to a sparse row or a different integer construction.

**Python carry check.** For $m=2,3,4$ the script directly enumerates integer triples from one corrected label $e=(M-1)/2$. At *each* of $P=5,7$ it finds respectively 7, 49, 343 triples in the predicted residue. In each of these six cases all of them have a single actual sum. The argument above works for arbitrary $e,m$.


## 2. Exact finite-field search
Here $p=p_0$, $\theta$ is the residue class of $X$, and the moduli for $q=25,49,125$ are respectively $X^2+2,\ X^2+1,\ X^3+X+1$. Each has no prime-field root and hence is irreducible in its degree. Use $g(t)=(t,t^2,t^3)$, $P_\alpha(t)=t^p-\alpha t$, and $W_s=\{1+j\theta:0\le j<s\}$.

| Family | Parametrization or set of components |
|---|---|
| moment | $g$ |
| hermitian | $(t,t^2,t^{p+1})$, including the stated $t^6$ in characteristic 5 |
| bch | $(t,t^{p+1},t^{p+2})$ |
| shear | $(t,t^2+\theta t^p,t^3+\theta t^{p+1})$ |
| as1_23, as2_23 | $(P_\alpha(t),t^2,t^3)$, respectively $\alpha=1,2$ |
| as1_bch, as2_bch | $(P_\alpha(t),t^{p+1},t^{p+2})$, respectively $\alpha=1,2$ |
| lin_all | $(t+t^p,t^2+t^{2p},t^3+t^{3p})$ |
| dickson | $(t,t^2,D_{p+2}(t,1))$, with $D_0=2,D_1=t,D_n=tD_{n-1}-D_{n-2}$ |
| twist_union | $g,\ (t^p,\theta t^2,t^3),\ (2t^{p^2},t^2,\theta t^3)$ |
| wild_cycle | The three cyclic coordinate rotations of $(t,t^{2p},t^{3p})$ |
| weights3, weights5 | $\bigcup_{w\in W_s} w g(F)$, for $s=3,5$ |
| wild_weights5 | Image of weights5 under $T(x,y,z)=(x,y^p,z^p)$ |

Each table entry is **$(|\Gamma|,\ \max R_3,\ \max_\Pi|\Gamma\cap\Pi|,\ \text{holes})$**. Planes are affine over the full extension field. All entries use the deduplicated union of row points.

| Family | 25 | 49 | 125 |
|---|---:|---:|---:|
| moment | 25, 6, 3, 12700 | 49, 6, 3, 96824 | 125, 6, 3, 1619750 |
| hermitian | 25, 12, 6, 14000 | 49, 97, 8, 107016 | 125, 12, 6, 1782500 |
| bch | 25, 30, 7, 13700 | 49, 27, 9, 105514 | 125, 30, 7, 1643806 |
| shear | 25, 12, 6, 12900 | 49, 12, 8, 98196 | 125, 12, 6, 1646000 |
| as1_23 | 25, 30, 5, 13564 | 49, 42, 7, 105292 | 125, 30, 5, 1716334 |
| as1_bch | 25, 60, 6, 15004 | 49, 117, 8, 115254 | 125, 48, 7, 1728292 |
| as2_23 | 25, 6, 5, 12700 | 49, 6, 7, 96824 | 125, 6, 5, 1619750 |
| as2_bch | 25, 30, 6, 13700 | 49, 27, 8, 105514 | 125, 30, 7, 1643806 |
| lin_all | 15, 48, 7, 15500 | 28, 93, 8, 117306 | 125, 6, 7, 1619750 |
| dickson | 25, 24, 7, 12964 | 49, 18, 9, 98418 | 125, 126, 7, 1648120 |
| twist_union | 73, 96, 9, 248 | 145, 90, 11, 1494 | 373, 108, 15, 22646 |
| wild_cycle | 71, 78, 15, 252 | 143, 111, 15, 1686 | 371, 180, 27, 22266 |
| weights3 | 73, 57, 8, 96 | 145, 78, 9, 880 | 373, 93, 9, 21080 |
| weights5 | 121, 186, 11, 0 | 241, 201, 15, 0 | 621, 246, 14, 0 |
| wild_weights5 | 121, 186, 13, 0 | 241, 201, 16, 0 | 621, 246, 18, 0 |

### Primitive Jacobian counts

Each entry counts ordered parameter triples where the primitive Jacobian determinant is zero, out of exactly $q^3$. A single component supplies all three slots. For a union we use its first three components in the listed order, taking weights in increasing order of $j$. The four metrics above always count every colour pattern.

| Family | 25 | 49 | 125 |
|---|---:|---:|---:|
| moment | 1825 | 7105 | 46625 |
| hermitian | 3625 | 18865 | 93125 |
| bch | 2305 | 9121 | 61505 |
| shear | 2425 | 9163 | 61625 |
| as1_23 | 1825 | 7105 | 46625 |
| as1_bch | 2305 | 9121 | 61505 |
| as2_23 | 1825 | 7105 | 46625 |
| as2_bch | 2305 | 9121 | 61505 |
| lin_all | 1825 | 7105 | 46625 |
| dickson | 2605 | 9595 | 61505 |
| twist_union | 625 | 2401 | 15625 |
| wild_cycle | 0 | 0 | 0 |
| weights3 | 1825 | 7105 | 46625 |
| weights5 | 1825 | 7105 | 46625 |
| wild_weights5 | 15625 | 117649 | 1953125 |

### What the Jacobians and counts establish

**Artin–Schreier in one coordinate.** $P'_\alpha=-\alpha$ gives an étale map on the affine line for $\alpha\ne0$. For the sum of three copies of $(P_\alpha(t),t^2,t^3)$, the tangent columns are $(-\alpha,2t_i,3t_i^2)$. Thus
$$
 \widetilde J=-6\alpha\prod_{i<j}(t_j-t_i).
$$
There are $3q^2-2q$ singular parameter triples, with precisely the three pair diagonals as divisors. For $(P_\alpha(t),t^{p+1},t^{p+2})$ the columns are $(-\alpha,t_i^p,2t_i^{p+1})$. The determinant is $-\alpha$ times that for bch, so the two Jacobians have the same zero count for either nonzero $\alpha$. These are sum-map statements in three variables.

For $\alpha=1$ the first coordinate lies in the trace-zero hyperplane over $\mathbb F_p$, since $\operatorname{Tr}(t^p-t)=0$. At least $(1-1/p)q^3$ targets are therefore missed for both AS1 rows. For $\alpha=2$, a nonzero kernel would require $t^{p-1}=2$, hence $2^{(q-1)/(p-1)}=1$. This fails at all three field sizes (the norm is $2^k$ in the prime field). The first-coordinate change is then an additive bijection of $H$, preserving the ordered triple counts up to a permutation of targets for the underlying moment or bch row. It can change plane incidences. Similarly, in the quadratic extensions lin_all has all three coordinates in the prime field by the trace formula, while at $q=125$ the map $x\mapsto x+x^5$ is bijective because a kernel element would satisfy $x^{5^3}=-x$.

**Frobenius and the Gauss map.** For hermitian the columns are $(1,2t_i,t_i^p)$. Subtracting the first column gives a determinant proportional to $uv^p-vu^p$ for $u=t_2-t_1,\ v=t_3-t_1$. If $u=0$ every $v$ works, otherwise $v/u\in\mathbb F_p$. This proves the count $q^2+pq(q-1)$. For twist_union the last two derivative vectors have the common polynomial factor $t$ in their coordinates. After dividing it out in each slot, the determinant is $6(\theta^2t_3-t_2)$, giving $q^2$ zeros. Throughout we differentiate the displayed polynomial parametrizations before evaluating on field points.

For wild_cycle each component is geometrically nonplanar (the three powers are distinct). Its tangent is a constant coordinate vector, and the one-of-each sum has $\widetilde J=1$ identically. Nevertheless at $q=125$ that coloured map misses **722,271** targets, has ordered maximum 18, and the uncoloured union still misses 22,266. In contrast, for wild_weights5 all tangent vectors are parallel and every coloured determinant is identically zero, yet the uncoloured row covers all three finite examples. In fixed small characteristic geometric nonplanarity need not imply independent tangent coordinate functions. These examples fall outside the large-characteristic, degree-at-most-four hypotheses of Theorem F. [E2, assumptions and Theorem F](../w1_review/README.md)

**Scaling from $25$ to $125$.** Every single parametrized row here has at most $q$ points. Even an optimal such row reaches at most $\binom{q+2}{3}$ targets, by forgetting slot order. Thus the deficit of any single row is asymptotically at least $(5/6-o(1))q^3$. The moment curve attains this counting ceiling, by Newton identities in characteristic $>3$. Among the unions, the hole fraction for twist_union goes from $248/15625=1.5872\%$ to $22646/1953125\approx1.1595\%$. For weights3 it goes from $0.6144\%$ to approximately $1.0793\%$. Two degrees cannot establish a power-saving exponent. For weights5 and wild_weights5 the hole count stays exactly zero, and the maximum rises from 186 to 246.

### Uniform estimates for the two fully covering examples

Take any extension degree $k\ge2$ in characteristic 5 or 7, any $\theta\notin\mathbb F_p$, and $W=W_5$ as above. Distinct weighted curves meet only at the origin, since $y/x=t$ at a nonzero point of $wg$, and then $x/t=w$. Thus $|\Gamma|=5q-4$. Each affine plane gives a nonzero polynomial in $t$ of degree at most three on each component, so its intersection has size at most 15.

Fix an ordered triple $w_1,w_2,w_3\in W$. No sum of one, two or three of them, allowing repetitions, vanishes. Indeed, such a sum is $s+c\theta$ with $s\in\{1,2,3\}$ and $c\in\mathbb F_p$. At infinity the three homogenized target equations give $\sum_i w_it_i^j=0$, $j=1,2,3$. Group equal nonzero $t_i$'s. If there are $r>0$ groups, the first $r$ equations have coefficient matrix $(t_i^j)$ on the group sums of weights. Its determinant is a nonzero Vandermonde times the product of the distinct nonzero parameters. All group sums would vanish, a contradiction. Thus the projective fibre misses infinity. A positive-dimensional projective component meets every hyperplane, so the fibre is zero-dimensional or empty. Bézout for degrees $1,2,3$ bounds its number of points by six. Summing over labels gives $\max R_3\le 6\cdot5^3=750$, uniformly in $k,\theta$. At target zero homogeneity forces all three parameters to be zero, giving exactly one uncoloured representation. [Milne, *Algebraic Geometry*, §7n](https://www.jmilne.org/math/CourseNotes/AG.pdf#page=152)

The coordinate map $T(x,y,z)=(x,y^p,z^p)$ is an additive bijection on $F^3$. Consequently $R_3(T\Gamma;Tv)=R_3(\Gamma;v)$ target by target. A plane cuts each transformed component via a nonzero polynomial with exponents among $0,1,2p,3p$, so the transformed plane maximum is at most $15p$. This proves three of the four uniform estimates for both families. The remaining finite-field question for these examples is whether one can choose $\theta$ along a bounded-gap sequence of degrees with $O(q^{3-\eta})$ holes for fixed $\eta>0$. Both constructions have exactly the same holes after relabelling. The finite counts do not settle this question.


## 3. Other finite groups
**Cyclic $R=\mathbb Z/p^3\mathbb Z$, with $p$ growing.** A cyclic row encodes in one base-$p^3$ digit and $d$ rows require only $d$ digits, so the carry budget in §5 is bounded. The prefix-shift argument also works for $p>3$. The obstruction to direct substitution is in §3.1. Every automorphism of $R^d$ preserves its order-$p$ subgroup $p^2R^d$. For fixed nonzero $e$ in this subgroup, uniform $G$ sends $e$ uniformly over its nonzero elements (reduction of $GL_d(R)$ surjects onto $GL_d(\mathbb F_p)$). Thus
$$
 \Pr(P_iGe=0)=(p^{d-i}-1)/(p^d-1),
$$
of order $p^{-i}$ for $i<d$, while (4) uses $p^{-3i}$. In fact $D=p^2R^d$ has the allowed size $p^d$ and every occupied prefix fibre has size $p^{d-i}$ for every $G$. This directly violates the initial $O(p^{d-3i})$ estimate for that input, even without padding in the $a=1$ case.

There is a conditional way to use a cyclic row. Suppose $B\subset R$ has size $O(p)$, full cyclic triple coverage, and cyclic $\max R_3\le K$. Also assume that the three-digit representatives $B'\subset\mathbb F_p^3$ meet every affine plane in at most $K$ points. Let $C=\{(0,i,j):0\le i,j\le2\}$. For any three-digit integer target, a cyclic witness has digitwise field sum equal to the target digits minus its incoming carries, a vector from $C$. Hence $B'+C$ has full vector-space coverage, by shifting one slot. Conversely, for a fixed field triple target, the cyclic integer sum of a witnessing digit tuple can have at most nine values because its raw overflows in the low two positions are each in $\{0,1,2\}$, and the top overflow disappears modulo $p^3$. Thus $\max R_3(B')\le9K$, $\max R_3(B'+C)\le9^4K$, and the plane cap becomes at most $9K$. This gives an ordinary prime-field input to the order-h lift on a suitable prime sequence. The extra digit-plane hypothesis is an additional input to this route. Python checked all 2,197 and 6,859 raw three-digit sum patterns for primes 5 and 7, respectively. In both cases the maximum number of cyclic targets for one field target was exactly nine.

**Mixed group $\mathbb F_p\times\mathbb F_{p^2}$.** Additively this is exactly $\mathbb F_p^3$. Fix a basis of the quadratic extension, use $GL_{3d}(\mathbb F_p)$, and test all $\mathbb F_p$-planes in the resulting three coordinates. For growing $p$ this recovers the original conditional lift with fixed digit length. A ring structure preserving the two factors is unnecessary. With fixed $p$ this one group has bounded size, and allowing the additive rank to grow raises the carry problem again.

**Products of order-two stages.** For a Cartesian product $B_1\times B_2$, ordered triple counts multiply, $R_3(v_1,v_2)=R_{3,B_1}(v_1)R_{3,B_2}(v_2)$. A full order-two row in a group of size $N$ already has $|B|\ge\sqrt N$. Its average triple count is $|B|^3/N\ge\sqrt N$. Taking direct products of such rows preserves this excess. An additional restriction coupling the factors would require a separate triple-count and coverage argument.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 verify.py 25
```
