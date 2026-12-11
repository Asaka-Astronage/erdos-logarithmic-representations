# Unrestricted three-sums in prime-field three-space

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. The largest supplied cover has 508 points at p = 127. The witness and its independent recount are finite.

At fixed size coefficient \(c\), a persistent reduction in sixth Fourier energy **is possible**. For every sufficiently large prime there are \(k=cp+O(1)\) points, with constant pair, triple and plane caps, whose ordered triple variance is at most
\[
6c^3-D(c)+O_c(p^{-1}),\qquad D(c)=\lfloor c\rfloor+\{c\}^6 .
\]
The proof uses unions of independently positioned pieces of the cubic moment curve. It supplies no power saving in the holes. At \(p=97,c=3\), one certified instance has variance \(5.833\mu\) and 9,132 holes. Here \(\mu=k^3/p^3\).

A second construction gives an **asymptotic hole ratio** of \((5/6)e^{1/6}=0.984467\ldots\) relative to \(e^{-c^3/6}\), with all the lift's moment and incidence bounds. Its full limiting count law is computed in §4.2. The largest finite cover found here has 508 points at \(p=127\), with ordered pair, plane and ordered triple maxima 8, 14 and 177. [Point certificate](repair.jsonl)

In the other direction, **every** such set has asymptotic ordered variance at least \(4c^3+d_2(c^3)-o(1)\), where \(d_2(m)\) is the product of the distances to the endpoints of the even-integer interval containing \(m\). This needs no cap. It gives an explicit obstruction above the counting threshold when the allowed cap or exponential moment is specified. The exact minimum at general \(c>1\), and the existence of a sequence with power-saving holes and the lift's side conditions, remain unresolved.

## 1. Fourier normalization and the factor six
Write \(G=\mathbb F_p^3,\ N=p^3,\ f=1_A,\ k=|A|\), and \(R_j=f^{*j}\) with counting convolution, ordered slots and repetitions allowed. All target expectations are uniform on \(G\). Let \(h=\Pr(R_3=0)\), \(V=\operatorname{Var}(R_3)\) and \(E_j=\sum_x R_j(x)^2\). Use \(\widehat f(\xi)=\sum_x f(x)\exp(-2\pi i\,\xi\cdot x/p)\), and put \(S_j=\sum_{\xi\ne0}|\widehat f(\xi)|^{2j}\). Then
\[
S_1=Nk-k^2,\quad S_2=NE_2-k^4,\quad S_3=NE_3-k^6,\quad
V=S_3/N^2.
\]
One factor \(N^{-1}\) is Fourier inversion in Parseval. The other averages over the target. Power means give the **exact finite inequality**
\[
 V\ \ge\ \frac{(Nk-k^2)^3}{N^2(N-1)^2}
 =\mu\,\frac{(1-k/N)^3}{(1-1/N)^2}.
\]
At \(k\sim cp\) its right side is \((1-o(1))\mu\). Equality requires constant nonzero-frequency magnitude. Inverting \(|\widehat f|^2\) then makes all nonzero ordered differences equally frequent, with multiplicity \(k(k-1)/(N-1)\). For \(1<k\asymp p\) this is strictly between zero and one for large \(p\). Thus this expression cannot be the exact extremum. The fourth-moment refinement \(N^2V\ge S_2^2/S_1\) follows from Cauchy–Schwarz for \(0<k<N\). In particular \(E_2\ge 2k^2-k\) by pairing permutations, which already yields \(V\ge4\mu-o(1)\) for fixed \(c\).

A distinct-entry unordered triple has six orderings, a double has three, and an all-equal triple has one. Counting ordered pairs of permutations of the same multiset gives
\[
 E_3\ge D_3(k)=36\binom{k}{3}+9k(k-1)+k=6k^3-9k^2+4k.
\]
The resulting variance bound is \(D_3(k)/N-\mu^2\). The missing subtraction of \(\mu^2\) would produce a spurious lower bound of \(6\mu\). For \(p>3,\ k\le p\) the formula **is the exact minimum**. On any \(k\)-point subset of \(K(t)=(t,t^2,t^3)\), Newton's identities recover the multiset from its sum. All equalities in \(E_3\) come from permutations. This minimizer has pair cap 2, plane cap 3 and triple cap 6. Its variance tends to \(6c^3-c^6\) for \(0<c\le1\). Complementation also preserves \(V\) by the nonzero-frequency identity.

For the uniform sparse-set benchmark, the mean distinct-entry unordered occupancy is asymptotically \(m/6\), \(m=c^3\). The corresponding ordered model \(6\,\mathrm{Pois}(m/6)\) has mean \(m\), variance \(6m\), and log MGF \((m/6)(e^{6\theta}-1)\). Literal \(\mathrm{Pois}(m)\) has variance \(m\) and log MGF \(m(e^\theta-1)\). Both are tabulated. The random-set expectation of \(V\) itself tends to \(6m\), as the finite calculation in §5 proves. An unordered *multiset* count cannot be substituted directly in the Fourier cube identity. In fact, by orbit counting, six times that count is \(R_3(x)+3\#\{(a,b):2a+b=x\}+2\#\{a:3a=x\}\).


## 2. An unrestricted lower bound from the mixed sum
**Theorem.** Put \(Q=1_A*1_A*1_{-A}\). For any even integer \(b\ge0\) with \(2k-1\ge b+1\),
\[
 V\ge(\mu-b)(b+2-\mu)
 +\frac{k}{N}(2k-1-b)(2k-3-b)-\frac{k^2}{N}.                 \tag{1}
\]
Consequently, for \(k/p\to c>0\),
\[
 \liminf V\ge B(m):=4m+d_2(m),\qquad
 d_j(m)=(m-j\lfloor m/j\rfloor)(j+j\lfloor m/j\rfloor-m).
                                                                    \tag{2}
\]
The cap-free finite bound \(V\ge \tfrac{k}{N-k}(2k-1-\mu)_+^2\) also holds for \(0<k<N\).

**Proof.** The Fourier transforms of \(Q\) and \(R_3\) have identical magnitudes, so they have the same mean and variance. On \(A\), \(Q(a)\ge2k-1\) by cancellation in either positive slot. Off the at most \(k^2\) exceptional values \(2a-b'\), exchanging the positive slots pairs the representations, so \(Q\) is even. The polynomial \(g(y)=(y-b)(y-b-2)\) is nonnegative on even integers, at least \(-1\) on all integers, and increasing for \(y\ge b+1\). Sum it on \(A\), then on its complement. The identity \(\mathbb E g(Q)=V+(\mu-b)(\mu-b-2)\) gives (1). Choose \(b=2\lfloor m/2\rfloor\) and pass to the limit. For the last bound apply the variance decomposition to the two conditional means on \(A\) and its complement. This removes the pair-energy upper estimate from the earlier mixed-sum argument and records the extra parity term. [earlier, Proposition 3](../w5_nonpoisson_cover/README.md)

For the all-positive sum, \(R_3\in6\mathbb Z\) outside the at most \(k^2\) targets \(2a+b'\). The same quadratic test with consecutive multiples of 6 gives \(V\ge d_6(\mu)-9k^2/N\). The diagonal, power-mean, mixed-sum and lattice bounds may all be applied at the same \(p,k\). Each is an inequality with explicit constants. Their maximum has no known attainability argument here for general \(c>1\). In particular, (2) precludes asymptotic variance below literal Poisson variance at every fixed positive \(c\).

The side conditions are compatible with (2). A pair cap \(S\) implies \(E_2\le S k^2\). For a projective normal \(n\), write \(H_n(u)=|A\cap\{n\cdot x=u\}|\). One-dimensional Parseval gives
\[
 p\sum_{[n]}\sum_u (H_n(u)-k/p)^2=Nk-k^2,\qquad
 \sum_u(H_n(u)-k/p)^2\le k(P-k/p)
\]
when \(P\) is the largest plane occupancy. This constrains the total energy along frequency lines. Neither identity specifies the phases in the inverse transform of \(\widehat f^3\) that determine individual holes. Section 4 gives sets with all three caps constant and \(V<6m-\epsilon_c\).


## 3. What the bounds imply about holes and higher moments
Always \(h\ge(1-\binom{k+2}{3}/N)_+\). Suppose \(L\ge6\) is fixed. The chord through 6 and \(L\) gives the finite bound
\[
 6Lh\ \ge\ V-(L-\mu)(\mu-6)
 -6L\,k^2/N-\mathbb E[(R_3-L)(R_3-6)\mathbf1_{R_3>L}].            \tag{3}
\]
Indeed the product is \(6L\) at zero, nonpositive on \([6,L]\), and at most \(6L\) at positive values below six, all of which are repeated-entry exceptions. A cap \(R_3\le L\) drops the last term. Under \(\mathbb E e^{\theta R_3}\le M\) it is at most
\(M\sup_{r>L}(r-L)(r-6)e^{-\theta r}\). This tends to zero as \(L\to\infty\). If a fixed cap \(T\ge6\) is given, \(L=6\lfloor T/6\rfloor\) is valid asymptotically as well, since larger counts are bounded repeated-entry exceptions.

* At \(m=6\), (2) gives \(B(6)=24\). A fixed cap gives \(\liminf h\ge4/L\). One fixed exponential moment gives a positive bound by first choosing a fixed \(L\) with tail cost below 24. For specified \(\theta,M\) the bound remains positive in a right neighborhood of 6 by continuity.
* At \(m>6\) almost-coverage with cap \(L\) requires \((L-m)(m-6)\ge B(m)\). For example, a cap of 60 gives \(\liminf h\ge (312-48m)/360\) throughout \(6\le m<6.5\). Here \(d_2(m)=(m-6)(8-m)\). This is an explicit extension above the counting threshold for that cap.
* For \(q\ge2\), \(\mathbb E|R_3-\mu|^q\ge V^{q/2}\). A positive lower bound on signed odd central moments does not follow from this inequality. Strong convexity on \([0,\infty)\) gives \(\mathbb E e^{\theta R_3}\ge e^{\theta\mu}+\theta^2V/2\). Paley–Zygmund at level zero gives \(1-h\ge\mu^2/(\mu^2+V)\), an **upper** bound on holes. Applied to \(Z=(R_3-\mu)^2\), it gives \(\Pr(Z>aV)\ge(1-a)^2V^2/\mathbb E Z^2\) for \(0<a<1\). Those targets can have positive representation counts on both sides of the mean.

**Moment cost of almost-coverage.** If \(h\to0,\ m>6\), and one positive exponential moment is uniformly bounded, any subsequential limiting law \(R\) is supported on \(6,12,\ldots\). Its mean is \(m\), and its variance is at least \(B(m)\) by uniform integrability of the squares. Put \(s=m-6,\ b=s+B(m)/s\). For any positive \(\theta\) for which a uniform bound \(M(\theta)\) is imposed, necessarily
\[
 M(\theta)\ \ge\ e^{6\theta}\!\left[1+\frac{s}{b}(e^{\theta b}-1)\right].      \tag{4}
\]
To see this, size-bias \(U=R-6\) by \(U/s\). Its new mean is \(\mathbb E U^2/s\ge b\). The function \((e^{\theta u}-1)/u=\int_0^\theta e^{tu}\,dt\) is increasing and convex. Jensen and Fatou give (4). It quantifies the growing moment cost as \(m\downarrow6\) and complements the truncation bound (3).

**Where a universal hole argument stops.** For *every* \(m>6\), take \(H\in6\mathbb N,\ H>m\). Give \(H\) probability \((m-6)/(H-6)\) and 6 the remaining probability. This zero-hole law has mean \(m\), variance \((m-6)(H-m)\), and finite MGFs at every fixed parameter. Increasing the fixed \(H\) meets (2), the lattice variance bound and the diagonal inequality simultaneously. A positive, nonconstant count law can thus meet all these scalar necessary conditions. The law is a witness to a limitation of the argument. Realizability as a convolution cube with the pair and plane constraints remains a separate geometric question. Without any caps the three coordinate axes cover at size \(3p-2\) for every prime. Their large plane intersections and representation peaks obstruct the lift. The known bounded representation construction for two summands measures a different convolution power. [Haddad and Helou, definition and Theorem 3.2](https://math.colgate.edu/~integers/a5cant2005/a5cant2005.pdf)

At \(c=3\) there is even a zero-hole scalar law **at the new lower bound**. Assign probabilities \(41/270,100/270,129/270\) to \(6,24,36\), respectively. Its mean is 27 and its variance is exactly 109. Thus the scalar argument still permits a cap of 36 and a sixth energy below the random benchmark at that density.


## 4. Constructions with a persistent saving
### 4.1 A fixed sixth-energy saving with all three caps constant

**Theorem.** Fix \(t\) and \(0<\alpha_i\le1\) with \(\sum_i\alpha_i=c\). Let \(k_i=\alpha_i p+O(1)\) be integers in \([1,p]\). At every sufficiently large prime there is a disjoint union of affine images of \(k_i\)-point pieces of \(K\) with size \(\sum k_i\), \(P\le3t,\ \max R_3\le27t^3,\ \max R_2\le27t^3\), and
\[
 V\le 6c^3-\sum_i\alpha_i^6+O_c(p^{-1})                       \tag{5}
\]
for the choice of \(t=\lceil c\rceil\) in the opening statement (the general error constant may depend on \(t\)). Taking as many full pieces as possible maximizes the displayed saving at fixed \(c\). At \(c=2.5,3,4\) the respective guaranteed savings below \(6m\) are \(2+1/64,3,4\), up to a vanishing error.

**Proof of the energy estimate.** Use independent uniform invertible linear maps \(M_i\) and translations \(u_i\). At a fixed nonzero frequency denote the contribution of piece \(i\) by \(Z_i\). The translation kills \(\mathbb E Z_i^a\overline Z_i^{\,b}\) when \(0\le a,b\le3,\ a\ne b,\ p>3\). The linear map samples a uniform nonzero frequency. For \(j=1,2,3\), its radial moment is exactly
\[
 a_{ij}=\mathbb E|Z_i|^{2j}=\frac{N E_j(K_i)-k_i^{2j}}{N-1},
 \qquad (E_1,E_2,E_3)(K_i)=(k_i,2k_i^2-k_i,D_3(k_i)).
\]
Thus \(a_{i1}=k_i+O(p^{-1})\), \(a_{i2}=2k_i^2+O(p)\), and \(a_{i3}=6k_i^3-k_i^6/N+O(p^2)\). Multinomial expansion gives exactly
\[
 \mathbb E|\textstyle\sum_i Z_i|^6
 =\sum_i a_{i3}+9\sum_{i\ne j}a_{i2}a_{j1}
 +36\sum_{i<j<l}a_{i1}a_{j1}a_{l1}.
\]
The leading term is \(6(\sum k_i)^3-\sum k_i^6/N\). Multiply by \((N-1)/N^2\). This first computes the expected variance for the sum of the indicators, allowing overlaps.

**Good frames and mixed triples.** Two independently translated pieces intersect with probability at most \(k_i k_j/N\). Write \(v_i=M_i e_3\) for the leading cubic vector. Require that every three distinct \(v_i\) are independent and that \(e_1^\top M_i^{-1}v_j\ne0\) for every \(i\ne j\). Independent uniform nonzero vectors fail the triple test with probability \(O(1/p)\) per triple. Conditional on \(M_i\), the second failure is membership of \(v_j\) in a plane, also of probability \(O(1/p)\). All conditions and disjointness hold together with probability \(1-O_t(1/p)\). Conditioning a nonnegative energy on this event increases the upper bound for its mean by at most the reciprocal of that probability. This proves existence in (5).

Each plane cuts a single piece in at most three points by its polynomial equation. For three slots of the same label, Newton gives at most six solutions. For labels \(i,i,j\), work in the coordinates of piece \(i\), subtracting translations. The sum \((u,v,w)=K(s)+K(t)\) satisfies \(2w=3uv-u^3\). Subtract the transformed \(j\)-curve from the target and substitute. The first coordinate has degree three with nonzero leading coefficient. Its cube gives a nonzero degree-nine term, while \(uv\) has degree at most six. There are at most nine third parameters, each leaving at most two ordered choices for the first two. For three distinct labels, invert the matrix of the three leading vectors. The three equations express each parameter's cube as a polynomial of total degree at most two. Reduction by total degree spans the quotient algebra by the 27 monomials having exponents at most two. Distinct field solutions give independent evaluation functionals by point interpolation, so there are at most 27. Sum over the \(t^3\) ordered label choices. Appending a fixed point bounds each pair count by a triple count. These arguments hold at every target, including exceptional values.

For a deterministic, finite algorithm one can enumerate good frames/translations for the fixed initial pieces \(t=0,\ldots,k_i-1\) on the curve and minimize the integer \(E_3\). For a faster randomized version, reject bad frames and overlaps, and accept once \(V\le6(k/p)^3-\tfrac12\sum(k_i/p)^6\). The conditional mean bound and Markov's inequality give a positive acceptance probability depending only on \(c\) for large \(p\). The implementation uses this half-saving threshold. At \(p=97\), its \(c=2.5,3,4\) rows have respectively 61,645, 9,132 and 17 holes. All maxima and point coordinates can be recovered from the saved parameters. [Constructor](curve_union.py) · [Frames and results](curve_union.jsonl)

### 4.2 A fixed improvement in holes with the lift's moment and incidence bounds

**Theorem.** For each fixed \(c\ge1\), take the full cubic moment curve \(K\) and add a uniform \((k-p)\)-subset of its complement, \(k=cp+O(1)\), \(k\ge p\). The empirical ordered representation law converges in probability to
\[
 6(B+Z),\qquad B\sim\mathrm{Bernoulli}(1/6),\qquad
 Z\sim\mathrm{Pois}((c^3-1)/6),\qquad B,Z\ \text{independent}.       \tag{6}
\]
Its empirical variance and MGF at each fixed positive parameter converge in probability to those of (6). With probability tending to one, the pair cap is at most 15 and the plane cap is \(O_c(\log p/\log\log p)\). Consequently there are deterministic selections with all the lift's side bounds and
\[
 h\longrightarrow \frac56 e^{-(c^3-1)/6},\quad
 \frac{h}{e^{-c^3/6}}\longrightarrow \tfrac56 e^{1/6}=0.984467\ldots,
 \qquad V\longrightarrow 6c^3-1.                              \tag{7}
\]
The limiting holes have **positive density**. This resolves the narrower question of whether any fixed improvement on Poisson holes can persist at growing primes under these side bounds.

**One-target law.** First take independent membership outside \(K\) with probability \(\rho\sim(c-1)/p^2\), \(c>1\). For a fixed target \(x\), make one event per distinct-entry unordered witness using fresh vertices. Its support is the set of fresh vertices required. A single fresh vertex determines the other two as a unique unordered core pair by the Sidon property. Two fresh vertices determine the remaining core point. Three fresh vertices must sum to \(x\). There are no repeated supports of the same size. Uniformly in \(x\) the numbers of supports of sizes one, two and three are
\[
 \binom p2+O(p),\qquad pN/2+O(p^2),\qquad N^2/6+O(pN+N).
\]
For the first estimate delete at most \(p\) candidate fresh vertices inside \(K\). For the second, each core point gives \((N-1)/2\) distinct pairs before excluding those meeting \(K\). For the third, two slots determine the third, and repeated slots or a core slot cost \(O(N+pN)\). The sum of the event probabilities tends to \(\lambda=((1+(c-1))^3-1)/6\).

The sum of joint probabilities over different overlapping events is \(O_c(p^{-1})\). For exactly one shared vertex, the counts for size pairs \(12,13,22,23,33\) are respectively \(O(p^3),O(p^2N),O(Np^2),O(pN^2),O(N^3)\): a vertex belongs to \(O(p)\) pairs and \(O(N)\) triples. Multiply each by \(\rho^{i+j-1}\). A 2-support belongs to at most one 3-support, and two 3-supports sharing two vertices coincide. The extra contribution is \(O(pN\rho^3)\).

For completeness, mark each event independently with probability \(1-z\), \(0\le z\le1\). The probability of no occurring marked event equals the probability generating function of the count at \(z\). Its difference from the product of individual avoidance probabilities is bounded by the sum, over overlapping pairs, of their joint probabilities plus the products of their probabilities. To prove this, expose avoidance events in a fixed order and telescope. In the step for event \(i\), first discard its earlier neighbors from the avoidance requirement; the other earlier events depend on disjoint coordinates from \(i\). Restoring neighbors costs the displayed pair terms by the union bound. The product tends to \(\exp(-\lambda(1-z))\) as the largest event probability tends to zero. This proves Poisson convergence uniformly in the target. A repeated-entry witness using a fresh vertex costs probability \(O(p\rho+N\rho^2+\rho)=o(1)\): the possibilities include \(2a+z,\,a+2z\) for \(a\in K\), \(2z+w\), and \(3z\).

The core alone covers \(\binom p3\) targets by a distinct triple with no other multiset representation. Its repeated-entry targets number \(O(p^2)\). The uniform fresh-count limit therefore mixes with the core Bernoulli as in (6). For fixed-size sampling, sandwich the expectation of each count CDF between independent samples whose expected fresh sizes are \(k-p\pm p^{2/3}\). Use a common random ordering of the complement, binomial concentration, and monotonicity of the CDF with respect to adding points. Both limits agree. For concentration of the empirical CDF about its expectation, changing one fresh point affects \(O(k^2)\) targets. The bounded-differences variance for independent fixed-length draws from the complement is \(O(k(k^2/N)^2)=O(1/p)\). The draws are all distinct with probability \(1-O(k^2/N)\), yielding the same convergence for sampling without replacement. At \(c=1\), no fresh points are needed; \(O(1)\) additional points affect \(O(p^2)\) targets and preserve uniform caps.

**Caps and uniform integrability.** Write \(q=(k-p)/(N-p)\); any \(d\) specified fresh vertices occur together with probability at most \(q^d\). For a pair target, the chance of at least four fresh hits in its translate of \(-K\) is \(O((pq)^4)\). The unordered distinct fresh pairs for it are disjoint, so the probability of four such pairs is \(O((Nq^2)^4)\). Summing over \(N\) targets gives \(o(1)\). Thus the ordered pair cap is at most \(2+2\cdot3+2\cdot3+1=15\) with high probability. A plane has \(p^2\) possible fresh vertices, hence the chance of at least \(j\) fresh hits is at most \((ep^2q/j)^j\). Choose \(j=\lceil5\log p/\log\log p\rceil\) and sum over \(p(p^2+p+1)\) planes, adding at most three core points.

Let \(F\) denote the event of pair cap at most 15. On \(F\), a fresh vertex occurs in at most \(3\cdot15\) ordered witnesses for a fixed triple target. Greedily choosing an ordered witness kills at most \(9\cdot15\) witnesses sharing a fresh vertex. If \(R_3(x)\ge6+135j\), one can select \(j\) witnesses with nonempty, pairwise disjoint fresh supports. The sum of \(q^{|\mathrm{support}|}\) over all ordered candidate witnesses with nonempty support is bounded by \(C_c\), by the preceding counts including repetitions. A union bound over unordered matchings now gives
\[
 \Pr(F,\ R_3(x)\ge6+135j)\le C_c^j/j!.
\]
This bound holds uniformly in \(p,x\). It bounds the expectation of the empirical MGF times \(\mathbf1_F\) at every fixed parameter. Truncating at a fixed count and then using the bound at a larger parameter controls the omitted tail in probability, since \(\Pr(F^c)=o(1)\). This proves convergence for the variance and each fixed MGF, whose limiting value is \((5/6+e^{6\theta}/6)\exp(\lambda(e^{6\theta}-1))\). A slowly growing finite list of integer parameters and CDF cutoffs gives deterministic selections with uniform bounds for every fixed parameter. This also avoids any claim about annealed MGFs on rare samples where \(F\) fails.

At \(p=97\), three fixed-size samples per coefficient gave mean hole ratios \(0.951,0.943,0.924\) at \(c=2.5,3,4\), using the realized \(k/p\). The ordered variance ratios were \(5.903,5.921,5.976\). The limit in (7) comes from the proof; three samples do not resolve a 1.55% asymptotic effect. [Sampler](hybrid.py) · [Witness seeds and histograms](hybrid.jsonl)


## 5. Spectral and structural autopsy
All 15 earlier witnesses were re-counted. Five have \(k=3p\); the others have \(k=2p\) or \(k=\lfloor2.5p+0.5\rfloor\). the multiple-tiling supplied ten unrestricted witnesses and ten deduplicated unions of saved colored factors. For the unions, the statistics below and in the archive are **self**-representation counts of the union. The stored histograms and maxima from the original runs agree. [Integer statistics](autopsy.json) · Exact spectra · [Autopsy code](autopsy.py)

**Reading the certificates.** In the JSON, histogram entry \(j\) counts bins of occupancy \(j\); tail entry \(j\) counts targets with \(R_3\ge j\). Raw first through fourth power sums are integers. They give the exact mean, variance and skewness by the usual centered formulas, and the finite MGF at arbitrary \(\theta\) is exactly \(N^{-1}\sum_j h_j e^{j\theta}\) for triple histogram \(h_j\). The log MGFs at \(0.02,0.05,0.1,0.25,0.5,1\) are numerical evaluations in the order empirical, literal Poisson, permutation-aware Poisson.

The compressed NPZ stores integer \(H_n(u)\) for each row label. Normals, in order, are \((1,a,b)\) lexicographic in \(a,b\), then \((0,1,a)\), then \((0,0,1)\). For \(\xi=sn,\ 1\le s<p\), the exact requested magnitude is
\[
 \left|\sum_{u=0}^{p-1}H_n(u)\zeta_p^{su}\right|,\qquad \zeta_p=e^{-2\pi i/p}.
\]
Every nonzero frequency has exactly one such address. This cyclotomic encoding preserves the spectrum exactly, including degeneracies; the JSON quantiles are approximate. The identity \(S_3=NE_3-k^6\) was checked against the spectrum for every row. Fourier zeros were identified exactly by equal plane counts in a parallel class, using the minimal polynomial of \(\zeta_p\).

**Exact random comparison.** For a uniform \(k\)-subset and fixed \(\xi\ne0\), expand three positive and three negative slots of \(|\widehat f(\xi)|^6\). A partition \(\pi\) of the six slots specifies equal point labels, with different blocks required to be distinct. Write \(b=|\pi|\) and give each block its signed slot total. The probability of selecting its \(b\) distinct points is \((k)_b/(N)_b\) with falling factorials. The character sum over injective assignments is exactly
\[
 \sum_{\rho} N^{|\rho|}\prod_{D\in\rho}(-1)^{|D|-1}(|D|-1)! .
\]
Here \(\rho\) ranges over partitions of the \(b\) blocks such that the combined signed total is zero modulo \(p\) in every group \(D\). This is inclusion-exclusion on equalities of block labels followed by character orthogonality. Multiply by the inclusion probability, sum over \(\pi\), and multiply by \(N-1\) to obtain \(\mathbb E_{\rm sets} S_3\), stored as an exact rational. For \(p>3\), a balanced group needs at least two slots, hence \(|\rho|\le3\). The leading nonzero-frequency terms are the six matchings of opposite signs, each contributing \(k^3+O_c(p^2)\); all remaining terms are \(O_c(p^2)\) or smaller for \(k\asymp p\). Thus \(\mathbb E_{\rm sets}V=6\mu+O_c(p^{-1})\). As a separate implementation check, the finite formula agrees with exhaustive averaging over the 2,925 three-point subsets at \(p=3\).

### earlier witnesses

The energy ratio is \(S_3/\mathbb E_{\rm sets}S_3\) at the same \(p,k\). The last column gives the ordered pair, plane and ordered triple maxima.

| \(p\) | \(k\) | Holes | \(V/\mu\) | Energy ratio | Skewness | Pair / plane / triple |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 22 | 150 | 3.370 | .631 | .59 | 4 / 7 / 27 |
| 11 | 28 | 6 | 3.353 | .627 | .28 | 6 / 9 / 39 |
| 11 | 33 | 0 | 3.292 | .618 | .19 | 6 / 10 / 54 |
| 17 | 34 | 786 | 4.068 | .723 | .64 | 4 / 9 / 33 |
| 17 | 43 | 86 | 4.240 | .751 | .55 | 8 / 9 / 54 |
| 17 | 51 | 0 | 4.210 | .745 | .32 | 8 / 10 / 63 |
| 23 | 46 | 2221 | 4.443 | .774 | .69 | 2 / 9 / 39 |
| 23 | 58 | 313 | 4.330 | .751 | .47 | 4 / 10 / 60 |
| 23 | 69 | 9 | 4.874 | .844 | .44 | 6 / 11 / 81 |
| 31 | 62 | 5975 | 4.749 | .816 | .72 | 4 / 9 / 39 |
| 31 | 78 | 1042 | 4.679 | .801 | .50 | 4 / 11 / 54 |
| 31 | 93 | 54 | 5.028 | .860 | .42 | 6 / 12 / 81 |
| 41 | 82 | 14826 | 5.005 | .853 | .75 | 4 / 10 / 48 |
| 41 | 103 | 2855 | 4.870 | .827 | .53 | 4 / 12 / 60 |
| 41 | 123 | 207 | 5.151 | .874 | .42 | 6 / 12 / 87 |

At \(p=41,k=123\), \(S_3=660649137600,\ \mu=27,\ V=139.081\). The nonzero Fourier magnitudes have minimum 0.0423, median 9.363, 99th percentile 22.967 and maximum 33.125. Exactly 2 planes have 12 points and 3 pair targets have six ordered witnesses. The full pair histogram is \((61540,116,7023,7,232,0,3)\). The 3p rows' sixth-energy ratios rise from .618 to .874, so an appreciable part of their small-prime saving disappears in this range.

| Threshold \(r\) | Targets \(R_3\ge r\), out of 68,921 | Fraction | \(6\,\mathrm{Pois}(4.5)\) tail |
|---:|---:|---:|---:|
| 36 | 18,981 | .27540 | .29707 |
| 48 | 4,534 | .06579 | .08659 |
| 60 | 663 | .00962 | .01709 |
| 72 | 66 | .00096 | .00240 |

At \(\theta=.1\), the empirical log MGF is 3.515, versus 2.840 for literal Poisson and 3.700 for the permutation-aware model. At \(\theta=1\) these values are 76.002, 46.394 and 1810.930. The finite right tail is lighter than the permutation-aware reference at the four displayed thresholds. A sequence of bounded empirical MGFs cannot be inferred from finitely many truncated histograms.

**Symmetry tests.** All 15 earlier sets affinely span three-space, have trivial affine stabilizer (including translations), have no vanishing nonzero Fourier coefficient, and admit no nonzero polynomial of total degree at most three vanishing on all points. The last assertion is the exact rank of monomial evaluation over \(\mathbb F_p\), with 20 columns at degree three. For the stabilizer, color each point by the histogram of occupancies of the planes through it. An affine map preserving the set preserves these colors. Enumerate color-compatible images of one affine frame and verify the induced map on the entire set. For all 15 rows, uniquely colored points alone already span affinely. One actual additive structure stands out: the 46-point set at \(p=23\) is Sidon, with maximum nonzero difference multiplicity one. The tests leave room for higher-degree descriptions and approximate symmetries.

### the multiple-tiling witnesses

| \(p\) | \(2p\) holes | \(2p\) energy ratio | \(3p\) holes | \(3p\) energy ratio | \(3p\) pair / plane / triple |
|---:|---:|---:|---:|---:|---:|
| 3 | 0 | .574 | 0 | .400 | 6 / 5 / 30 |
| 5 | 2 | .580 | 0 | .451 | 6 / 7 / 42 |
| 7 | 22 | .566 | 0 | .585 | 6 / 8 / 45 |
| 11 | 163 | .652 | 0 | .805 | 6 / 10 / 57 |
| 13 | 317 | .728 | 0 | .823 | 6 / 10 / 60 |

The unrestricted \(p=3\) rows have affine stabilizer orders 4 and 8 at \(2p,3p\), with 2 and 8 vanishing nonzero frequencies. The \(p=5,2p\) row has stabilizer order 2. All other unrestricted the multiple-tiling rows have trivial affine stabilizer. The colored-factor unions can behave quite differently: the saved \(p=13,m=3\) union has pair cap 49, plane cap 37, and sixth energy 11.409 times its fixed-size random expectation. Its colored convolution is constant. [All 35 distributions and stabilizer orders](autopsy.json)


## 6. Matched-start scaling and finite covers
Each run starts from a uniform \(k=\lfloor cp+0.5\rfloor\)-subset. Two algorithms receive the same two random permutations of its point indices. For each index, remove the current point, leaving \(g\), \(b=g*g\), \(r=g*g*g\). Writing \(T_xv(y)=v(y-x)\), the exact increment from reinserting \(x\) is
\[
 d_x=3T_x b+3T_{2x}g+\delta_{3x}.
\]
The **hole search** ranks locations by \(\langle 1_{r=0},T_x1_{b>0}\rangle\). It evaluates the actual hole count and energy for an eight-location shortlist and keeps the old point available. Equal shortlist gains use increasing point ID. The ranking can miss gains involving two or three copies of the inserted point. The **energy search** scores *every* admissible insertion by exact sixth energy. With \(C(u,v)(x)=\sum_y u(y)v(y-x)\), the score up to an \(x\)-independent constant is
\[
 6C(r,b)(x)+6C(r,g)(2x)+2r(3x)+18C(b,g)(x)+6b(2x)+6g(x).
\]
This follows by expanding \(\|r+d_x\|_2^2\). The omitted constant is \(\|r\|_2^2+9(\|b\|_2^2+|g|)+1\), where \(|g|\) here denotes support size. Two inverse real FFTs evaluate all variable correlations after transforming \(g\). Scores are rounded to integers, and every accepted energy value is checked by an integer sum of squares. Unchanged scores retain the current point. The experiments use a fixed sweep budget; neither method certifies a global minimizer.

Each cell gives **hole fraction divided by \(e^{-c^3/6}\) / variance divided by \(\mu=k^3/N\)**. Entries average three matched starts per coefficient through 31 and use one start thereafter. The CSV includes both the nominal and realized-\(k/p\) hole ratios, the uniform starts, min/max across seeds, and the exact random-set variance normalization. The prime and coefficient combinations skipped in the extension are marked with a dash. [Summary table](scaling_summary.csv) · [Three-start witnesses](scaling.jsonl) · [Larger-prime witnesses](extended.jsonl)

| \(p\) | 2.5, holes | 2.5, energy | 3, holes | 3, energy | 4, holes | 4, energy |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | .000 / 2.333 | .053 / 1.895 | .000 / 2.691 | .000 / 1.832 | .000 / 2.922 | .000 / 1.634 |
| 11 | .051 / 3.636 | .166 / 2.776 | .000 / 3.173 | .023 / 2.546 | .000 / 4.036 | .000 / 2.285 |
| 13 | .092 / 3.596 | .213 / 3.038 | .000 / 3.455 | .082 / 2.870 | .000 / 4.647 | .000 / 2.551 |
| 17 | .212 / 4.043 | .290 / 3.406 | .000 / 3.966 | .110 / 3.232 | .000 / 4.897 | .000 / 3.004 |
| 19 | .272 / 4.215 | .352 / 3.593 | .004 / 4.528 | .153 / 3.435 | .000 / 5.027 | .000 / 3.194 |
| 23 | .342 / 4.415 | .429 / 3.917 | .052 / 4.824 | .219 / 3.691 | .000 / 5.302 | .000 / 3.421 |
| 29 | .453 / 4.661 | .491 / 4.234 | .149 / 4.991 | .343 / 4.006 | .000 / 5.406 | .000 / 3.758 |
| 31 | .469 / 4.669 | .524 / 4.309 | .166 / 5.051 | .316 / 4.076 | .000 / 5.525 | .480 / 3.832 |
| 41 | .573 / 4.940 | .623 / 4.646 | .296 / 5.203 | .414 / 4.416 | .000 / 5.544 | 1.245 / 4.155 |
| 53 | — | — | — | — | .000 / 5.606 | .288 / 4.440 |
| 61 | .680 / 5.197 | .724 / 4.991 | .453 / 5.358 | .573 / 4.826 | .000 / 5.644 | .000 / 4.594 |
| 79 | — | — | — | — | .000 / 5.687 | .087 / 4.840 |

At \(c=3\), the hole search moves from zero holes through \(p=17\) to 1,141 at \(p=61\), or .453 of the Poisson benchmark. At \(c=2.5\) its ratio reaches .680. The finite gains shrink over the measured range. At \(c=4\) every hole-search result covers, but the nominal random benchmark predicts only 0.008 holes at \(p=7\), 0.694 at 31 and 11.49 at 79. For the energy search \(V/\mu\) increases with \(p\) at each tested coefficient; the matched uniform starts at 61 have ratios 5.988, 5.979 and 5.996. These runs do not distinguish eventual convergence to the uniform value from a smaller limiting gap. The constructions in §4 establish persistent gaps by other mechanisms.

**Plane bias and repairs.** At \(p=79,c=4\) the hole-search cover has 46 points in its largest plane, while the energy result has plane cap 15 and one hole. The first-ID tie rule can favor a coordinate plane when many insertions tie. To test whether this concentration was needed, a separate pass sampled tied proposals uniformly, accepted only strict hole reductions, and stopped at coverage. At 79 it started from the energy row. At 97 and 127 it started from good-frame curve unions of §4.1. The cap was 64 attempted removals. Every attempt accepted a strict improvement in these three runs.

| \(p\) | \(k\) | Holes before | Exchanges | Holes after | Max pair | Max plane | Max triple | \(V/\mu\) after |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 79 | 316 | 1 | 1 | 0 | 6 | 15 | 153 | 4.850 |
| 97 | 388 | 17 | 3 | 0 | 8 | 13 | 174 | 5.894 |
| 127 | 508 | 42 | 6 | 0 | 8 | 14 | 177 | 5.925 |

The 127-point field has 2,048,383 targets. The certificate includes every point and the exchange history. A single exchange can introduce at most \(O(k^2)\) new targets; fixing a positive-density residual eventually needs \(\Omega(p)\) exchanges. These small edit counts and finite caps give no bound on the number of exchanges or on the caps along an infinite sequence. [Repair code](repair.py) · [All three covers](repair.jsonl) · [Independent cap checks](verified_caps.csv)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 verify.py
```
