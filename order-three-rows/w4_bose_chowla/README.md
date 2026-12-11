# Bose–Chowla translates and coverage

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note.

**Bose–Chowla verdict.** In the native group of order $M=p^3-1$, put $B=B_0+T$, $k=|T|$, $m=|3T|$. For fixed $k$, the missed fraction is $(5/6)^m+O_k(p^{-1/2})$, uniformly over the labels, logarithm generator and degree-three field element. Even $k=o((\log p)^{1/3})$ leaves $p^{3-o(1)}$ holes. At order $k=\Theta((\log p)^{1/3})$, power-saving coverage and even full coverage are attainable. The maximum ordered triple count at that order is $\Theta(\log p)$. Bounded carries give the same threshold in order of magnitude for ordinary translates modulo $p^3$ and their digit-vector images. This rules out the ordinary-translate family for the the preceding weak row criterion independently of the digit-plane question.

**Subgroup verdict.** For $H$ of order $q$ prime to $p-1$ and $p>3$, we obtain $r_{3,H}(0)=2q\,|H\cap\ker\mathrm{Tr}|$. Every affine line meets $H$ in at most three points. The trace identity explains the exceptional zero at 109 and the factor 24 at 251. Nonzero coverage is a separate question. There is a counting obstruction below $q/p=\sqrt[3]6$, and the mean excludes any fixed positive logarithmic exponent in $q/p$ for Weak-F3. For fixed limiting $q/p>\sqrt[3]6$, neither a universal positive miss density nor a covering sequence with all the required bounds is proved here. No integer T1 or sublogarithmic basis follows.

Counts are ordered with repetition. $R_j$ is the maximum over targets, $jS$ the support, and planes and lines are affine. [the preceding conventions and weak lift](../w3_noncurve_weak/README.md) · Excluded approaches

## 1. A uniform splitting theorem for translated triple sums
Let $K=\mathbb F_{p^3}$, let $g$ generate $K^*$, let $\theta\in K\setminus\mathbb F_p$, and take $B_0=\{\log_g(\theta+t):t\in\mathbb F_p\}$. Write $P$ for the monic minimal polynomial of $\theta$. Each $z\in K$ specifies a unique monic cubic $Q_z=P+I_z$ with $Q_z(\theta)=z$ and $\deg I_z\le2$. Thus $\log_g z\in3B_0$ exactly when $Q_z$ splits completely over $\mathbb F_p$. Unique factorization gives the $B_3$ property, also $B_2$ by padding. The support has exactly $\binom{p+2}3$ elements. [Bose–Chowla argument](https://arxiv.org/abs/2104.12711)

**Theorem 1.** Let $p>3$ and let $a_1,\ldots,a_m$ be distinct elements of $K^*$. For uniform $z\in K^*$,
$$
 \Pr(\text{none of }Q_{a_i z}\text{ splits completely})
 = (5/6)^m+O\!\left(m2^m/\sqrt p+m^2/p\right). \tag{1}
$$
The implied constant is absolute. Small primes or large $m$ may give a vacuous error. Take $a_i=g^{-s}$ for the distinct $s\in3T$. Repeated label sums contribute just one test each.

### Distinguishing the branch surfaces

Over the algebraic closure, the three independent coordinates are $y_j=Q(\theta_j)$ with $\theta_j$ the conjugates of $\theta$. Multiplication of the field input by $a$ acts diagonally with entries $a,a^p,a^{p^2}$. The discriminant surface $D$ of monic cubics is irreducible, parametrized by $(X-r)^2(X-s)$. At a double, nontriple root its tangent plane consists of cubics $Q'$ with $Q'(r)=0$. Indeed the infinitesimal variation satisfies $\delta Q(r)=0$, and varying $r,s$ spans the two-dimensional kernel when $r\ne s$. The discriminant is reduced there, as seen by perturbing the constant term. The triple-root locus has dimension one.

The only invertible diagonal map preserving $D$ is the identity. For generic $r$, Lagrange interpolation gives the tangent plane
$$
 1+\sum_{j=1}^3 \frac{y_j}{P'(\theta_j)(r-\theta_j)}=0 .
$$
A diagonal stabilizer with entries $d_j$ permutes these generic tangent planes. Normalizing constant coefficients to one gives $r'-\theta_j=d_j(r-\theta_j)$ for all $j$. Equality for generic $r$ forces the three slopes equal and then, since the $\theta_j$ are distinct, equal to one. Thus the pullbacks $D_i$ for distinct multipliers are distinct irreducible surfaces, even for specially chosen labels depending on $p$.

### Slicing by lines with a uniform error

Sample independent uniform $u,v\in K$ and set $z=u+tv$, $t\in\mathbb F_p$. Each pencil is $U_i(X)+tV_i(X)$, where $U_i=Q_{a_i u}$ and $V_i=I_{a_i v}$. Outside a fraction $O(m^2/p)$ of pairs, the following hold simultaneously.

1. Each $V_i$ is a separable quadratic, coprime to $U_i$.
2. Each pencil discriminant in $t$ has degree four and four simple roots. Different pencils have disjoint sets of roots.

For detail on uniformity, the failures are detected by leading coefficients, discriminants and resultants of polynomials of absolute bounded degree in the six line parameters. Each test polynomial is nonzero over the algebraic closure. For the first tests the coefficient pair varies freely. For the others a generic line avoids the singular loci and pairwise intersections of the distinct $D_i$, all of dimension at most one. Tangent lines at smooth points form a family of dimension at most $2+1=3$ in the four-dimensional space of lines. Thus a generic line meets each surface transversely. The degree-four coefficient for $U+tV$ is the leading coefficient of $V$ squared times its quadratic discriminant. This gives a nonempty good open set in every characteristic $p>3$. The polynomial zero bound over $\mathbb F_p$ and a union bound give the exceptional fraction.

On a good line the root cover is the rational map $X\mapsto -U_i(X)/V_i(X)$ of degree three. It is geometrically connected. The four simple branch values have transposition inertia, and infinity is unramified because the three poles are simple. The transitive geometric group is $S_3$. For any subset of $s$ pencils, the joint geometric group is $S_3^s$. Inertia at a branch point supplies an element supported in its single factor. Conjugation by the surjective projection onto that factor supplies all its transpositions. The arithmetic group embeds in the same product by its action on the separate root sets, so it equals the geometric group.

The smooth projective joint Galois cover has degree $d=6^s$ and genus $O(sd)$ by tame Riemann–Hurwitz, with at most $4s$ branch values. Over an unramified rational parameter its rational fibre has $d$ points at complete simultaneous splitting and zero otherwise. Hasse–Weil, division by $d$, and removal of the branch fibres and infinity give probability $6^{-s}+O(s/\sqrt p)$. Inclusion–exclusion on a good line gives total error $O(m2^m/\sqrt p)$, including ramified parameters. Average over $u,v,t$. The unconditional $z$ is uniform on $K$, and removing zero costs $O(p^{-3})$. This proves (1). For background on function-field splitting statistics see [Entin](https://arxiv.org/abs/1805.05454) and [The Chebotarev density theorem for function fields](https://www.sciencedirect.com/science/article/pii/S1071579721001477).

### Consequences for coverage and multiplicity

- **Fixed $k$.** The minimum asymptotic missed fraction is $(5/6)^{\binom{k+2}3}$. Distinct unordered triple label sums attain it, for example $T=\{4^j:0\le j<k\}$ for sufficiently large $p$. For $k=6$ the exponent is 56 and the fraction is $3.68002\cdot10^{-5}$. The proposed $e^{-36}$ treats recycled base triples as independent.
- **Distribution and maximum.** For fixed $k$, let $w_s$ count *ordered* label triples summing to $s$. The asymptotic law of $r_3$ is that of $6\sum_{s\in3T}w_s Z_s$, with independent Bernoulli$(1/6)$ variables, up to $O_k(p^{-1/2})$ in probabilities using the weights at that prime. The simultaneous-splitting calculation and inclusion–exclusion give the joint law. Ramified targets cost $O(m/p)$. Two distinct translates intersect in at most one point by $B_2$. The fraction of targets involving a multiply labelled point is $O(k^2(kp)^2/p^3)$. Else each fully split label assignment supplies six ordered choices and the triples have unique labels. The exact native maximum is eventually $6k^3$, since the all-split pattern has positive density. Its onset can be far beyond the computed primes.
- **Below threshold.** For $m=o(\log p)$, (1) gives the relative asymptotic $(1+o(1))(5/6)^m$. In particular $k=o((\log p)^{1/3})$ leaves fraction $p^{-o(1)}$. Highly colliding labels can perform worse at larger $k$.
- **At threshold.** Choose the radix-four labels with $m=\binom{k+2}3=(1/10+o(1))\log p$. Their ordinary triple sums remain distinct modulo $M$ because $3\cdot4^{k-1}<M$. Equation (1) gives missed fraction $p^{-\log(6/5)/10+o(1)}$, since its error is at most $p^{-1/2+(\log2)/10+o(1)}$. This is an explicit power saving at every sufficiently large prime. Full coverage costs only a constant factor in $k$. For hole density $\delta\le p^{-\eta}$, take $S$ consisting of 0 and $L>3/\eta$ independent uniform shifts. Then $3(B+S)\supset3B+S$ and the expected number missed is at most $M\delta^L<1$. Greedily choosing each shift by averaging also works. All components remain ordinary translates of $B_0$.
- **Triple cost.** For $k=o(p)$, $kp-\binom k2\le |B|\le kp$, so $R_3\ge |B|^3/M\ge(1-o(1))k^3$. The labelled upper bound is $6k^3$. A triple cap $(\log p)^{o(1)}$ forces $k=(\log p)^{o(1)}$. Larger families are excluded by taking subfamilies.
- **Pairs at threshold.** The universal native cap is $2k^2$. One can choose labels giving a bounded pair cap together with the same power saving. Choose $k$ independent uniform labels with the small critical coefficient above. With probability $1-o(1)$ all unordered triple label sums are distinct, since each nontrivial coincidence has probability at most $3/M$. At target $v$ a successful unordered label pair with row $e_i+e_j$ (loops allowed) has label sum in $v-2B_0$, of density $O(1/p)$. Four rationally independent rows do this jointly with probability $O(p^{-4})$. Freeze all variables outside a nonsingular four-column minor. Its bounded absolute determinant bounds the kernel size modulo $M$ by Smith normal form. A union bound over $M O(k^8)$ choices excludes rank four anywhere. In rank at most three, project to at most three coordinates injective on the row span. Nonnegative projected rows of coordinate sum at most two have at most ten possibilities. Each gives at most four ordered representations, hence $R_2\le40$ even counting labels. The full-cover enlargement costs at most $|S|^2$ in pair multiplicity. This bounded-cap assertion is existential for the labels.
- **Sharp worst-case pairs.** Conversely take $T=-Y$ for any $k$-element $Y\subset B_0$. Then $B_0+T$ contains the symmetric set $Y-Y$ of size $k(k-1)+1$ by the Sidon difference property. Thus $r_2(0)\ge k(k-1)+1$. Here $m=\binom{k+2}3$ by $B_3$, so even the optimal native miss law is compatible with a quadratic pair peak. The same choice in the cyclic group of order $N$ gives $\Omega(k^2)$ opposite pairs, since a nonzero cyclic difference has at most two base representations. Their digit sums take at most four vector values by the incoming carries, giving a vector pair peak of the same order. In contrast, an arithmetic progression of $k$ labels has $m=3k-2$ when its step is 1 and there is no wraparound, so at the critical $k$ it still misses $p^{3-o(1)}$ native targets.


## 2. Cyclic transfer and digit incidence
Put $N=p^3=M+1$. Let $A$ be the least representatives of $B_0$ and form $C=A+T\bmod N$ with $k$ distinct labels modulo $N$, also represented by least residues. Each represented cyclic target $v\in[0,N)$ satisfies $v=\sum b_i+\sum t_i-lN$ for $0\le l\le5$. Reducing modulo $M$ gives a **necessary** native test with at most $6\binom{k+2}3$ multipliers. For a represented digit-vector target encoded by $v$, the three individual encodings sum to $v+e_0p+e_1p^2+e_2N$, with independent digit overflows $e_j\in\{0,1,2\}$. Combining the up to three individual reductions modulo $N$ with $e_2$ gives at most $54\binom{k+2}3$ native tests. If one starts with translates modulo $M$ and then encodes, individual reductions vanish modulo $M$, giving at most $27\binom{k+2}3$ tests for vectors and $3\binom{k+2}3$ for cyclic targets. The encodings include every native residue. Applying (1) to these enlarged sets proves positive missed density for fixed $k$ and $p^{3-o(1)}$ misses below threshold in every version. The constants with carries are lower bounds. In particular $o(p)$ additions cannot repair a fixed-$k$ row in any of the three laws: $u$ added points can supply at most $3u(kp+u)^2$ additional targets, while the deficit is $\Omega_k(p^3)$.

Conversely, for a covered native target $0\le v<M$ some raw sum is $\sum(b_i+t_i)=v+jM$ with $0\le j\le5$. Adding $j$ to one label gives $v\bmod N$. For the extra target $v=M$ use the witness of 0 with correction $j-1$. Thus Minkowski addition of $[-1,5]$ to the label set transfers native power-saving or full coverage to cyclic coverage. To transfer to vectors, the two incoming cyclic carries are each $0,1,2$. Include vector translations $(0,i,j)$, $0\le i,j\le2$, to absorb them on one summand. Each such translation of a point is its original encoding plus $pi+p^2j-hp^2\bmod N$, with $h=0,1$ from the middle digit. A fixed further enlargement by **ordinary cyclic labels** therefore suffices, retaining the original cyclic witnesses. There is simultaneous full coverage with $O((\log p)^{1/3})$ ordinary cyclic labels.

| Quantity | Native $B_0+T$ | Ordinary mod-$N$ translates $C$ | Digit vectors of $C$ |
|---|---:|---:|---:|
| $R_2$ upper bound | $2k^2$ | $4k^2$ | $16k^2$ |
| $R_3$ upper bound | $6k^3$ | $18k^3$ | $162k^3$ |
| $R_3$ lower bound, $k=o(p)$ | $(1-o(1))k^3$ | $(1-o(1))k^3$ | $(1-o(1))k^3$ |

For cyclic counts fix ordered labels first. At order $j$ the raw base sum has at most $j$ lifts. A digit target permits $j^2$ cyclic targets. Two distinct cyclic translates meet in at most two points: at most two raw differences, each nonzero and of magnitude less than $M$, hence unique by native $B_2$. Size and averaging give the lower bounds. The random native pair bound also transfers. Every cyclic labelled pair corresponds to a native labelled pair at one of at most four offsets, and the base points and labels specify its realization. At a vector target allow four cyclic targets. The fixed label enlargements cost only constants.

Write $P_0,J_0$ for the maximum digit plane and line of $A$. A cyclic translation decomposes into at most four vector translations on the digit cube, by its two binary incoming carries. Hence $\lceil|C|/p\rceil\le P(C)\le4kP_0$, $J(C)\le4kJ_0$. For native translates the upper factor is $8k$, since reduction by $M$ gives two possible cyclic shifts. Any $b$ points in a dimension-$d$ affine flat contribute $b^3$ triples on at most $p^d$ targets. Thus $P_0\le(162p^2)^{1/3}$, $J_0\le(162p)^{1/3}$. Similarly $P(C)\le162^{1/3}kp^{2/3}$ and $J(C)\le162^{1/3}kp^{1/3}$. Exact asymptotic incidence orders for the digits remain unresolved. Coverage already rules out the weak criterion.

**Two digit directions have constant caps for the base set.** For digits $(x_0,x_1,x_2)$ of $b$, the integer digit sum is $b\bmod(p-1)$ modulo $p-1$. Fixing this residue fixes $\mathrm N(g^b)$, since $\mathrm N(g)$ generates $\mathbb F_p^*$. On $B_0$ this norm is the monic cubic $\mathrm N(\theta+t)$ in $t$, taking each value at most three times. A plane $x_0+x_1+x_2=c\bmod p$ permits at most three integer digit sums, so contains at most **nine** base points. Also every affine line of direction $(1,1,1)$ contains at most **three**. Parameterize by the low digit in ordinary increasing order. The two other digits wrap at most once each, producing at most three pieces, each of constant encoded residue modulo $v_0=p^2+p+1$. The base exponents are distinct modulo $v_0$ since two of $\theta+t$ can be scalar multiples only if equal. These two bounds hold for every prime under consideration and any generator. They do not bound the other plane normals or line directions.

An invertible affine change of digit coordinates preserves the maxima and reindexes vector sums. Exponentiation gives the line $\theta+\mathbb F_p$ with line and plane maximum $p$, $R_2=p$, $R_3=p^2$ in the additive field. After scaling by $k$ field elements the individual lines persist. As a nonlinear extension, any map obtained by using a bounded list of vector translations on different pieces of the digit set still incurs only boundedly many shifts in the necessary native tests, by the same carry argument. General nonlinear embeddings and independently dilated/repaired hybrids are outside this deduction.


## 3. Bose–Chowla scaling data
The table gives native missed fractions, with one deterministic seed per prime and nested label sets. All displayed native rows have the maximum possible number of distinct triple labels. The Poisson comparison is the expression in the question. The native theorem is uniform in the seed.

| $p$ or model | $k=2$ | $k=3$ | $k=4$ | $k=6$ |
|---|---:|---:|---:|---:|
| 11 | .36617 | .07970 | .00602 | 0 |
| 17 | .40126 | .11217 | .01323 | 0 |
| 23 | .43326 | .12223 | .01833 | .00008220 |
| 31 | .44142 | .12897 | .01876 | 0 |
| 41 | .45364 | .13788 | .01837 | 0 |
| 59 | .46229 | .14452 | .02233 | .00001461 |
| 79 | .46795 | .15111 | .02260 | .00003448 |
| 101 | .47003 | .15161 | .02262 | .00001941 |
| 127 | .47465 | .15413 | .02371 | .00002734 |
| **Proved limit** | **.48225** | **.16151** | **.02608** | **.00003680** |
| $e^{-k^3/6}$ | .26360 | .01111 | .00002331 | $2.32\cdot10^{-16}$ |

The seeded cyclic six-translate hole counts at these nine primes are $0,0,2,1,2,8,20,32,87$, reproducing all five the preceding counts and extending the range. At 127, six translates leave 56 native holes, 87 cyclic holes and zero digit-vector holes. The last two use exactly the same points and two addition laws. At a prime of this size even the strong fixed-$k$ obstruction for vectors can be invisible. The following are full maxima and counts, with $P,J$ measured on the cyclic row's digits. Triples of numbers in the middle columns are native / cyclic / vector. [All 135 profiles including exact shifts](bc.csv)

| $p=127$, $k$ | Size in each law | Holes | $R_3$ | $R_2$ | $P,J$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 127 | 1698878 / 1711272 / 1722714 | 6 / 18 / 24 | 2 / 4 / 4 | 9, 3 |
| 2 | 254 | 972259 / 996672 / 756853 | 48 / 84 / 84 | 6 / 8 / 6 | 14, 3 |
| 3 | 381 | 315722 / 339547 / 96932 | 162 / 186 / 168 | 10 / 8 / 8 | 17, 4 |
| 4 | 508 | 48563 / 55603 / 2994 | 282 / 312 / 270 | 12 / 12 / 10 | 18, 4 |
| 6 | 762 | 56 / 87 / 0 | 618 / 624 / 540 | 16 / 16 / 12 | 22, 5 |

For the single base digit set at $p=11,17,23,31,41,59,79,101,127$, the plane maxima are respectively $7,5,7,6,7,8,8,9,9$, and the line maxima $3,3,3,3,3,3,3,4,3$. The vector pair maxima are 3 at 11 and 4 at every later sample. This tests incidence growth without assuming an asymptotic fit.

The label dependence is already visible at $p=127$. Six consecutive labels have $m=16$ and leave 102,231 native holes. Six radix-four labels and the negatives of six base elements both have $m=56$ and leave 57 and 71 holes, respectively. Their pair maxima are 16 and 31. All three tested primes in this comparison had base digit-sum plane maximum 4 and diagonal-line maximum 1. [Structured label profiles](structured_labels.csv) · [Exact calculation](structured_labels.py)


## 4. Subgroup spikes reduce to a distinguished trace plane
Let $q=|H|$, $D=(p^3-1)/q$, $v_0=p^2+p+1$, $d=\gcd(q,p-1)$ and $L=q/\gcd(q,v_0)$. Then $d=|H\cap\mathbb F_p^*|$ and $L=|\mathrm N(H)|$ for the field norm. If $d=1$ then $q\mid v_0$ and $L=1$. The converse can fail at 3 when $p\equiv1\bmod3$. All primes in the proofs below exceed 3.

For any subgroup, normalizing by the first term gives
$$
 r_{3,H}(0)=q\,r_{2,H}(-1)
 =q\,\deg\gcd\!\left(X^q-1,(-1-X)^q-1\right).
$$
Both polynomials split in $K$ and their roots are simple. Equivalently the number of solutions to $u^D+v^D+1=0$ with $uv\ne0$ is $D^2r_{2,H}(-1)$. At $q\asymp p$, $D\asymp p^2$. Applying just the smooth Fermat curve genus $(D-1)(D-2)/2$ and Hasse–Weil over $K$ gives an error of order $p^{3/2}$ after division by $D^2$, too large even to decide vanishing. Also $r_{2,H}(0)=q$ if $q$ is even and 0 otherwise. If $3\mid q$ then $1+\omega+\omega^2=0$ already forces a triple spike.

**Theorem 2.** If $d=1$, put $s=|\{h\in H:\mathrm{Tr}(h)=0\}|$. Then
$$
 r_{2,H}(-1)=2s,\qquad r_{3,H}(0)=2qs,\qquad 3\mid s.
$$
The zero triples, as unordered triples, are exactly the multiplicative translates of triples $\{h,h^p,h^{p^2}\}$ with $\mathrm{Tr}(h)=0$ in $H$.

*Proof.* A normalized solution has $x,-1-x\in H$ and both have norm one. Neither can be scalar, since the only scalar in $H$ is 1 and $-2\ne1$. Set $a=\mathrm{Tr}(x)$ and $b=\mathrm{Tr}(x^{-1})$. Since $\mathrm N(1+x)=2+a+b=-1$, we have $b=-3-a$. Thus $x$ has minimal polynomial
$$
 f_a(X)=X^3-aX^2-(a+3)X-1.
$$
The map $T(X)=-1/(1+X)$ permutes its roots: $(1+X)^3 f_a(T(X))=-f_a(X)$. It has order three and no fixed root here, since a fixed root has degree at most two. Thus Frobenius sends $x$ to $T(x)$ or $T^2(x)=-(1+x)/x$. The second case is exactly $1+x+x^{p+1}=0$. Inversion interchanges the two cases since $T(1/x)=1/T^2(x)$. Conversely every $x\in H$ satisfying $1+x+x^{p+1}=0$ supplies the normalized pair $(x,x^{p+1})$, and dividing the relation by $x$ gives the inverse case. The two sets of first entries are disjoint.

The map $h\mapsto x=h^{p-1}$ is bijective on $H$, and $1+x+x^{p+1}=\mathrm{Tr}(h)/h$. This counts $s$ solutions in each branch and identifies the unordered triples after scaling. Frobenius acts in orbits of three on the trace-zero points, since no scalar in $H$ has zero trace. All three entries of a zero triple are distinct. In particular a nonzero spike in this class is at least $6q$. This also gives the cheap test $s=\deg\gcd(X^q-1,1+X+X^{p+1})$. ∎

For a certificate entirely in the prime field, the last displayed gcd is 1 at $(p,q)=(109,571)$ and $(263,1417)$. At $(251,1471)$ its coefficients in ascending order are $(1,130,200,55,86,248,218,181,186,35,91,133,1)$. These are ordinary Euclidean-algorithm computations, independent of field generators and discrete logs. [Prime-field and additive verifier](verify_subgroups.py)

At $p=109$ there are zero such Frobenius orbits. At 251 there are four, giving $2\cdot1471\cdot12=35304$. An odd order alone only removes the pair spike at zero. Multiplying all of $H$ by one field element preserves the zero peak. Translating $H$ additively by $u$ moves the peak to $3u$. Adjoining 0 gives the exact formula
$$
 r_{3,H\cup\{0\}}(v)=r_{3,H}(v)+3r_{2,H}(v)+3\,1_H(v)+1_{\{0\}}(v).
$$
It can fill only $O(q^2)$ additional targets, so it preserves any positive limiting hole fraction at $q=p^{1+o(1)}$. If just 0 is missing it fills it at once.

### Nonzero cosets and coverage

For $v\ne0$, the exact per-target count is the frequency of the key $v^q$ among $(1+x+y)^q$, $x,y\in H$. Fixing the normalized pair leaves exactly one possible first summand when the keys agree. Pair counts similarly use $(1+x)^q$. Thus a missing key costs $q$ points. The nonzero maximum, zeros of this histogram, and its average are different statistics. An exact pair test at arbitrary $v$ is $\deg\gcd(X^q-1,(v-X)^q-1)$.

Unordered triples of nonzero sum have trivial stabilizer under simultaneous multiplication (the sum itself has trivial stabilizer). There are at most $\binom{q+2}3/q$ such orbits and $(p^3-1)/q$ target cosets. Consequently for $q/p\to c$ the missing nonzero fraction is at least $\max(0,1-c^3/6)-o(1)$. Above $\sqrt[3]6$ the bound becomes vacuous. The mean number of unordered triple orbits per nonzero target coset is asymptotic to $c^3/6$ when $q/p\to c>0$: at most $q^2$ ordered triples sum to zero and repeated-entry triples also number $O(q^2)$. An average of this size gives no independence law. With $q=p\alpha$ the ordered maximum is at least $\alpha^3$ by averaging. Thus $\alpha\asymp(\log p)^{1/3}$ forces $R_3=\Omega(\log p)$ even with ideal nonzero coverage. For $\alpha=(\log p)^{o(1)}$ the mean leaves the weak bound possible. Neither Theorem 1 nor its Bernoulli model applies: the subgroup index grows with $p$ and the subgroup has no fixed list of cubic splitting tests.

### Affine lines and affine planes

Each radial line meets $H$ in 0 or $d$ points. On any affine line $x=u+tb$ with $b\ne0$, $\mathrm N(u+tb)$ is a cubic in $t$ with nonzero leading coefficient $\mathrm N(b)$. Since the norm takes just $L$ values on $H$,
$$
 d\le J(H)\le\min(p,3L).
$$
In particular **every** affine line has at most three points in the scalar-free case, even as $q/p$ grows. Adjoining zero there preserves this cap, since only radial lines gain a point.

Write a plane as $\mathrm{Tr}(\alpha x)=c$. For $c=0$, project radially to the Singer cyclic group $K^*/\mathbb F_p^*$ of order $v_0$. The image of $H$ has order $h=q/d$. A projective line is a translate of the trace-zero difference set $E$ of size $p+1$. The difference property also follows directly: a nontrivial Singer multiplier takes a projective line to a different line (proportional trace forms imply a scalar), and two such lines meet once. For populations $b_i$ of $E$ on the cosets of the order-$h$ subgroup,
$$
 \sum_i b_i=p+1,\qquad \sum_i b_i(b_i-1)=h-1,\qquad P_{\rm through\ 0}=d\max_i b_i.
$$
The second identity counts each nonidentity quotient-group element in the order-$h$ subgroup once as a ratio of two elements of $E$. Hence $P_{\rm through\ 0}\le d(1+\sqrt{4h-3})/2$. The zero-spike test uses one distinguished plane, not this maximum. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

For $c\ne0$ let $b$ count the points on one plane $\Pi$. Count ordered distinct pairs in $H\cap\Pi$ by their ratio $w\in H$. Nonidentity scalar ratios contribute zero (parallel disjoint planes). For a nonscalar ratio, $\Pi\cap w^{-1}\Pi$ is an affine line and gives at most $3L$ pairs. Hence $b(b-1)\le3L(q-d)$. In the scalar-free case these inequalities give
$$
 \lceil q/p\rceil\ \le P(H) \le (1+\sqrt{1+12q})/2.
$$
The lower bound follows from $p$ parallel planes partitioning space. The upper bound allows square-root growth but does not force it. No $O(\log p/\log\log p)$ upper bound, or growing lower bound for fixed $c$, follows. A union of $k$ cosets has plane cap at most $kP(H)$ and line cap at most $3kL$. When all cosets have the same norm the sharper $3$ line bound holds for norm-one $H$ by the same cubic equation.

### A uniform nonzero pair bound on norm cosets

For $H$ of norm one and $v\ne0$, the number of pairs $x+y=v$ in any two prescribed multiplicative cosets of $H$ is $O(1+\sqrt q)$ with an absolute constant. This improves the trivial bound $q$ but falls short of the desired pair cap. In particular $R_{3,H}(v)\ll q(1+\sqrt q)$ by summing the pair counts, since $-1\notin H$ for odd $p$ and norm one.

Here is a proof that includes exceptional norm values. Write $u=x/v$. In the split coordinates of the norm torus, $u=(X,Y,A/(XY))$ with $A=\mathrm N(x/v)\ne0$. Since $\mathrm N(1-u)=B=\mathrm N(y/v)\ne0$, the allowed points lie on the plane torus curve
$$
 (1-X)(1-Y)(XY-A)-BXY=0
$$
of degree at most four. No component in the torus is a coset of a one-dimensional subtorus. Indeed, on such a coset at least one of $X,Y$ varies as a nonconstant monomial in the parameter, and equals 1 somewhere over the algebraic closure, contradicting $B\ne0$.

Each irreducible torus component has an absolutely bounded stabilizer under coordinatewise multiplication. Its irreducible Laurent equation can be chosen as a factor of the quartic. Its exponent differences must span rank two, since rank one gives a univariate Laurent polynomial in a primitive character and irreducibility over the algebraic closure gives a subtorus coset. A diagonal stabilizer multiplies the equation by a constant (its finite exponent support rules out shifting that support). It annihilates two independent exponent differences of bounded size, giving at most their bounded absolute determinant many possibilities. There are at most four components. Consequently only $O(1)$ shifts can take any component to any other, since the shifts for a specified pair form a stabilizer coset.

Let $b$ count the allowed first entries. Ordered pairs of distinct first entries have ratios $w\in H$. Such multiplication gives distinct diagonal shifts $(w,w^p)$ in the split coordinates. For all but $O(1)$ ratios, the two torus curves have at most 16 common points by Bézout, applied to components meeting the torus. Each exceptional ratio accounts for at most $b$ pairs. Thus $b(b-1)\le16q+O(b)$ as claimed. For $k$ cosets the nonzero pair cap is consequently $O(k^2(1+\sqrt q))$; an opposite pair of cosets can still force a peak at zero.


## 5. What the subgroup measurements decide
The table reports the **number of missing nonzero cosets**, with denominator. In particular zero itself is excluded in that column. $P_0^\mathrm{lin}$ is the largest plane through 0, $P$ the largest unrestricted plane and $J$ the largest affine line. The 109 and 263 rows with no holes off zero were checked again by an independent additive pair table, counting triples for a representative of every target coset. [Subgroup profiles](subgroups.csv) · [All eligible orders in two windows for $251\le p\le400$](subgroup_windows.csv) · [Direct additive verifier](verify_subgroups.py)

| $p$ | $q$ | Trace-zero $s$ | $r_3(0)$ | Missing nonzero cosets | $R_{3,\ne0}$ | $R_2$ | $P_0^\mathrm{lin},P,J$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 61 | 3 | 366 | 0 / 36 | 165 | 6 | 7,13,3 |
| 83 | 367 | 3 | 2202 | 0 / 1558 | 276 | 6 | 8,12,2 |
| 109 | 571 | 0 | 0 | 0 / 2268 | 267 | 6 | 7,19,3 |
| 191 | 403 | 0 | 0 | 3709 / 17290 | 66 | 2 | 5,12,2 |
| 251 | 1471 | 12 | 35304 | 0 / 10750 | 987 | 24 | 12,21,3 |
| 257 | 1087 | 3 | 6522 | 4 / 15616 | 222 | 6 | 9,18,2 |
| 263 | 763 | 0 | 0 | 397 / 23842 | 126 | 2 | 8,12,2 |
| **263** | **1417** | **0** | **0** | **0 / 12838** | **330** | **6** | **11,18,2** |
| 337 | 883 | 0 | 0 | 2367 / 43344 | 138 | 6 | 7,15,3 |
| 347 | 1327 | 0 | 0 | 14 / 31486 | 210 | 6 | 10,21,2 |
| 379 | 787 | 6 | 9444 | 16551 / 69174 | 120 | 12 | 7,13,3 |
| 397 | 1699 | 3 | 10194 | 1 / 36828 | 240 | 6 | 8,18,3 |
| 449 | 2083 | 3 | 12498 | 0 / 43456 | 276 | 6 | 10,16,2 |

At 109 the per-target triple histogram has positive entries in all 2268 nonzero bins. Its mean off zero is $571^3/(109^3-1)=143.757\ldots$ and its maximum is 267. The trace test accounts for the missing singleton. The repaired maxima $(R_2,R_3,P,J)$ are $(6,267,19,3)$. At 263 the composite order $1417=13\cdot109$ gives a full repaired row with $(6,330,18,2)$. At the same prime, the zero-free order 763 misses 397 orbits. Thus the trace test alone cannot predict nonzero coverage. For $p=191,263$ (order 763), $337,347$, the nonzero miss fractions are $.21452,.01665,.05461,.000445$. The corresponding $e^{-(q/p)^3/6}$ values are $.209,.0171,.0499,.0000895$. The Poisson comparison at order 1417 is $4.78\cdot10^{-12}$, below the one-coset resolution. For the systematic two-window scan the planes range from 12 to 22 and the lines from 2 to 3. These sample ranges distinguish neither bounded from logarithmically growing plane occupancy nor Poisson from structural coverage in the limit.

### Coset unions, pruning and other alternatives

For $A=\bigcup_{j=1}^k a_jH$ use one first-entry representative $a_j$ per component. The histogram of $(a_j+x+y)^q$ over $j$ and $x,y\in A$ gives exact nonzero counts, multiplying only the zero bin by $q$. A pure zero spike persists in every coset union of a spiking $H$.

Conversely, if $H$ is zero-free, then random multiplicative cosets of it have a useful stability property. For any mixed pattern of three labels there is a singleton label. For independent uniform multipliers, condition on the other labels and average the singleton multiplier. The expected number of ordered zero triples of this pattern is at most $q^3/(p^3-1)$. Each actual zero triple produces a free orbit of length $q$ in the same pattern. Hence the probability of *any* mixed zero is $O(k^3q^2/p^3)$. Opposite or duplicate cosets have probability $O(k^2q/p^3)$. At $k,q/p=(\log p)^{o(1)}$ these probabilities tend to zero. This handles the zero obstruction for random cosets of a zero-free seed and leaves nonzero coverage and maxima to be controlled.

For a finite check take $H,gH,g^2H$, where $g$ is the fixed primitive field generator. All nine prefixes in the CSV had zero-free triples. In order of one, two and three cosets the missing coset counts are as follows.

| $p,q$ | Target cosets | Missing for $k=1,2,3$ | $R_3$ for $k=3$ | $R_2,P,J$ for $k=3$ |
|---|---:|---:|---:|---:|
| 107, 91 | 13462 | 12164, 5738, 831 | 102 | 6,11,3 |
| 163, 133 | 32562 | 29717, 15550, 2686 | 60 | 4,10,3 |
| 191, 169 | 41230 | 36735, 16061, 1766 | 72 | 4,12,3 |

A translate of $H$ preserves the full representation profile up to reindexing. To eliminate a genuine triple spike by deletion costs at least $q/3$ points: by transitivity one point meets at most $3r_3(0)/q$ ordered zero triples. There is also a uniform large zero-free subset: take the points for which a linear functional has value strictly between $p/3$ and $2p/3$ in least representatives. Three such values have sum strictly between $p$ and $2p$. Averaging over all linear functionals retains at least $(1/3-O(1/p))q$ points. For this subset $C$, $R_3(C)\le\max_{v\ne0}r_{3,H}(v)$, and $k$ additive translates cost at most a factor $k^3$ in that bound. There is no estimate here on the holes after pruning. The earlier three-translate repair at 83 supplies a finite example. Even relabelling *all* the points by $k$ additive shifts cannot disperse a spike sufficiently when $k$ is fixed: assign one shift to each original point. The original zero triples land on at most $\binom{k+2}3$ new targets, and each resulting triple has at most $k^3$ preimages. A growing original spike still forces a growing maximum.

The entire norm-one torus has $p^2+p+1$ points, giving mean ordered triple multiplicity of order $p^3$. A full trace plane or translate contains $p^2$ points, and three summands stay on one plane. A projective cap controls incidences of directions, while the affine representatives still determine the nonzero additive fibres. None of these facts produces the simultaneous weak bounds. The surviving subgroup candidate has $q/p=(\log p)^{o(1)}$, small scalar intersection, zero-free or substantially pruned seed, power-saving nonzero coverage, subpower-of-log triple cap, adequate planes, and a low pair cap. Scalar-free seeds solve the affine-line test uniformly. The data and theorems above do not establish the other tests on an infinite sequence.


## 6. Divisors and bounded-ratio primes
The bare order question for $p^3-1$ is substantially easier than finding orders with suitable radial lines. For example, $q=p-1$ is always available. In $[4p,6p]$ take $q=13(p-1)/3$ for primes $p\equiv1\bmod3$, $p\equiv3\bmod13$. Then $13\mid p^2+p+1$. The prime number theorem in this fixed progression supplies primes in every sufficiently large dyadic interval, and $q$ is in the stated window. More generally for any fixed open interval of positive ratios choose a sufficiently large fixed prime $\ell\equiv1\bmod3$ and an integer $m$ coprime to $\ell$ with $\ell/m$ in the interval. Impose $p\equiv1\bmod m$ and $p$ equal to an order-three residue modulo $\ell$ by CRT. Then $q=\ell(p-1)/m$ works eventually. These groups contain at least $(p-1)/m$ scalar points.

For any fixed $\alpha>0$ and large dyadic $X$, choose a prime $\ell\equiv1\bmod3$ in $[1.3(\log X)^\alpha,1.6(\log X)^\alpha]$, by the fixed-modulus prime number theorem. Choose $p\in[X,2X]$ in an order-three class mod $\ell$, possible by Siegel–Walfisz uniformly for this polylogarithmic modulus. Now $q=(p-1)\ell$ lies between $p(\log p)^\alpha$ and $2p(\log p)^\alpha$ for large $X$. It contains all scalars. Taking one prime in every other dyadic interval gives successive ratios between 2 and 8. Thus the unrestricted window has a bounded-ratio sequence even in this growing regime. [Uniform prime-number theorem](https://arxiv.org/abs/2108.10878)

For $d=1$ the available orders must instead divide $p^2+p+1$. If $u q=a p+b$ for fixed integers with $a\ne0$, then $q\mid b^2-ab+a^2$, by reducing $a^2(p^2+p+1)$ modulo $q$. This positive integer prohibits an unbounded exact linear family, including prime or composite orders. A fixed congruence can force a fixed divisor but gives no comparable-size divisor by itself. For a small nontrivial scalar intersection, $q/d$ still divides $p^2+p+1$ (project to $K^*/\mathbb F_p^*$); the divisor must be at least $q/d$. No proof of an infinite bounded-ratio sequence for the scalar-free windows below is obtained.

The following exhausts primes in each interval and counts primes admitting at least one divisor of $p^2+p+1$ prime to $p-1$. “Fixed” means $4p\le q\le6p$. “Slow” means $p(\log p)^{1/3}\le q\le2p(\log p)^{1/3}$ with natural logarithms. The third data column further restricts the fixed-window divisor to be prime. [All endpoints, counts and finite gap ratios](divisors.csv)

| Dyadic lower endpoint | Primes | Fixed | Fixed, prime order | Slow |
|---:|---:|---:|---:|---:|
| 128 | 23 | 3 | 1 | 5 |
| 256 | 43 | 6 | 3 | 8 |
| 512 | 75 | 5 | 4 | 11 |
| 1024 | 137 | 15 | 5 | 23 |
| 2048 | 255 | 28 | 13 | 38 |
| 4096 | 464 | 53 | 13 | 88 |
| 8192 | 872 | 115 | 37 | 153 |
| 16384 | 1612 | 154 | 39 | 268 |
| 32768 | 3030 | 331 | 99 | 526 |

Every tested dyadic interval has a hit in each column. The largest ratios between consecutive tested hits, including inter-block pairs, are about 1.4544, 1.7751 and 1.2389 for fixed, prime-order fixed and slow windows. This measures divisor availability only. The scans of full additive profiles cover a much shorter range.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 verify_subgroups.py
```
