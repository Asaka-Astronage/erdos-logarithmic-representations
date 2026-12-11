# Triple convolution energy, coverage and representation bounds

Research draft with integer witnesses and a separately implemented verifier. General arguments are presented as paper proofs. The pre-existing mod-3 Lean result is identified separately. No A/B/C grade or separate ChatGPT referee report is recorded for this release. [Earlier residue bounds and Lean sources](../../RESIDUE-LOWER-BOUNDS.md)

The unrestricted asymptotic variance bracket at size \(3p\) tightens from \([109,159]\) to **\([109,157.507875]\)**. The upper bound holds along all sufficiently large primes, with absolute pair and triple caps. Its proof is in §1. The construction does not establish the plane bound or control the hole density required for the integer lift. Section 2 distinguishes two genuine representation levels at each prime from two atoms of a limiting law. Sections 3–4 give the finite searches and the two attacks on the order-two frontier. Section 5 identifies the moment obstruction at 24 and the exact status of the residue-density and coverage questions.

## 1. A rounded moment curve improves the sixth-energy bound

Use counting convolution, including order and repetitions. Put \(G=\mathbb F_p^3\), \(N=p^3\), \(R=1_A^{*3}\), \(\mu=|A|^3/N\), and \(V=N^{-1}\sum_x(R(x)-\mu)^2\). Write \(e_m(v)=\exp(2\pi i v/m)\). For a list of points, use its multiplicity function until injectivity has been imposed. With \(S(\xi)=\sum_a e_p(\xi\cdot a)\),
\[
 V=N^{-2}\sum_{\xi\ne0}|S(\xi)|^6.
\]

**Theorem.** For every sufficiently large prime \(p\) there exists a set of exactly \(3p\) points in \(G\) with
\[
 V\le 162-27(11/20)^3+o(1)=1260063/8000+o(1).
\]
The sets can have \(\max R\le6000\) and a constant ordered pair cap. The observed peaks are much smaller. The previously proved upper bound of 159 still applies to the class requiring uniform pair, triple and plane caps together. [Wave 7, §§2, 4, 7](../w7_unrestricted_cover/README.md)

**Construction.** Let \(q\) be the first prime above \(3p\). The prime number theorem gives \(q/p\to3\). Take \(K(t)=(t,t^2,t^3)\) for \(t\in\mathbb F_q\). Apply an invertible affine map \(X_t=M K(t)+u\). In each coordinate identify \(X/q\) with a point on \(\mathbb R/\mathbb Z\) using the least representative. Round to the nearest point of the \(p\)-mesh and use its label in \(\mathbb F_p\). Require the \(q\) labels to be distinct, then keep any \(3p\). Enumeration of frames and translations with minimum resulting integer energy gives a deterministic finite construction.

**The cap and the collision probability.** A prescribed rounded triple sum fixes each coordinate of the source sum \(X_s+X_t+X_v\), divided by \(q\), to an arc of length \(3/p\) on the circle. For large \(p\), that arc has at most ten \(q\)-mesh points since \(3q/p<10\). For each of the at most \(10^3\) source vectors the three power sums determine the multiset of parameters by Newton's identities in characteristic \(>3\). Hence the ordered cap is \(6\cdot10^3\), even for a list counting all parameter labels. Appending a fixed point bounds pairs as well. For a uniform invertible frame and uniform translation, the images of any two distinct parameters are a uniform distinct pair in \(\mathbb F_q^3\). Each rounding cell contains \(O(1)\) source vectors, so the probability of any collision is \(O(q^2/q^3)\).

### 1.1 A finite Fourier expansion for perturbed rounding

Fix an integer \(B\ge2\), independent of \(p,q\). Before rounding, add independent noise to each parameter in each coordinate, on the unit circle with Fejér density
\[
 F_{Bp}(x)=(Bp)^{-1}\left|\sum_{j=0}^{Bp-1} e^{2\pi i jx}\right|^2.
\]
Use a superscript \(J\) for the perturbed list. This device estimates the energy of the original rounding. For an integer character \(v\) of one output coordinate the conditional expectation given source position \(x\) on the circle is
\[
 \sum_{\substack{k\equiv v\pmod p\\ |k|<Bp}} h_B(k/p)e^{2\pi i kx},\qquad
 h_B(z)=\operatorname{sinc}(z)(1-|z|/B)_+,\quad
 \operatorname{sinc}(z)=\sin(\pi z)/(\pi z).
\]
Integrating the character of the rounded label on its \(p\) cells gives the sinc coefficient and the congruence. Convolution with the even Fejér kernel multiplies by the triangular factor. Take the value 1 at zero. Three coordinates give the product of these coefficients. The zero character is exactly 1.

Choose initially all nine entries of \(M\) independently and uniformly in \(\mathbb F_q\), allowing singular matrices, and \(u\) uniformly and independently. Write \(\xi\) in centered integer representatives and put \(n=p^{-1}\xi\bmod q\) coordinatewise. Scalar \(p^{-1}\) is in \(\mathbb F_q\). For a power \(e\ne0,\ |e|\le3\), all frequencies of the conditional mean of the output character \(e\xi\), divided by \(p\) in \(\mathbb F_q\), have the form \(w=en+\ell\) with bounded integral offsets \(\|\ell\|_\infty\le B+2\). Thus the actual source character is \(pw\).

**Generic-frequency identity.** Except for \(O_B(q^2)\) output frequencies,
\[
 \mathbb E_{M,u,J}|S^J(\xi)|^6=D(q),\qquad D(q)=6q^3-9q^2+4q. \tag{1}
\]
Form the finite set \(D_B\) of all \(\ell/e\) in \(\mathbb F_q^3\) for the offsets and nonzero signed integers just described. Exclude those \(n\) for which \(-n\) belongs to the affine span of any subset of \(D_B\) of affine dimension at most two. There are \(O_B(1)\) such subspaces. The carrier map \(\xi\mapsto n\) is injective because \(q>p\). This also excludes zero frequencies and proportional pairs among distinct \(n+\ell\) for \(e=1\).

Expand three positive and three negative slots, grouping equal parameter values. A group of net multiplicity zero contributes 1 before averaging. For groups with net multiplicities \(e_j\ne0\), conditional independence across distinct parameters \(t_j\) permits the Fourier expansion above in each group separately. For a term to survive the uniform translation and the three independent columns of \(M\), orthogonality requires
\[
 \sum_j w_j t_j^i=0\quad (i=0,1,2,3),\qquad w_j=e_j n+\ell_j. \tag{2}
\]
If the normalized offsets \(\ell_j/e_j\) have affine span of dimension at most two, genericity gives a linear functional \(L\) with \(L(n+\ell_j/e_j)=1\) for every \(j\). Annihilate the span of their differences and normalize on one translated offset. Applying \(L\) gives equality of the first three power sums of the positive and negative multisets with multiplicities \(|e_j|\). The two lengths agree and each is at most three. Newton's identities give equal multisets. Their supports were disjoint and some \(e_j\ne0\), a contradiction.

If the offsets affinely span three-space, the columns \(w_j\) have linear rank three. With \(s\le6\) distinct \(t_j\), the matrix of powers \(0,\ldots,3\) has nullity \(\max(0,s-4)\le2\) by Vandermonde. Equation (2) would put three independent vectors in that kernel. Thus only tuples with identical positive and negative multisets survive. They contribute exactly \(36\binom q3+9q(q-1)+q=D(q)\), proving (1).

### 1.2 The energy lost upon conditioning on an invertible frame

At a generic \(\xi\), write \(c_w=\prod_{i=1}^3 h_B(k_i/p)\) for the first-power coefficients, \(k_i\equiv\xi_i\bmod p\) and \(w=k/p\bmod q\). These are distinct frequency labels for fixed \(B\) and large \(q\). The probability that \(M^\top w=0\) is exactly \(q^{-3}\). Two different such events intersect with probability \(q^{-6}\) by pairwise linear independence. Consequently the disjoint events that *just one* specified frequency is killed have probability \(q^{-3}+O_B(q^{-6})\) each and all have singular \(M\).

For fixed \(M\) killing \(w\), the Fourier coefficient at \(pw\), in the translation \(u\), of \(\mathbb E_J S^J(\xi)\) is \(q c_w\). Each parameter contributes the same coefficient because \(M^\top w=0\). Hölder bounds its absolute value by \((\mathbb E_{u,J}|S^J(\xi)|^6)^{1/6}\). Subtract the contribution of the disjoint events from (1), then divide by \(\Pr(M\text{ invertible})=\prod_{j=1}^3(1-q^{-j})\). This gives uniformly at generic frequencies
\[
 \mathbb E_{\mathrm{GL},u,J}|S^J(\xi)|^6
 \le q^3\left(6-\sum_w|c_w|^6\right)+O_B(q^2). \tag{3}
\]
The subtraction explains the improvement over the permutation-aware random variance.

**Exceptional frequencies.** For nonzero \(w\), \(M^\top(pw)\) under \(\mathrm{GL}\) is uniform on nonzero vectors. Parseval and the Newton count give \(\sum_v|\widehat{1_K}(v)|^6=q^3D(q)\), with the sum over all source frequencies. The sixth norm of \(\widehat{1_K}(M^\top(pw))\) is \(O(\sqrt q)\). A first-power expansion has \(O_B(1)\) terms. Conditional on \(M,u\), subtracting the noise mean from \(S^J\) gives a sum of \(q\) independent centered complex variables bounded by 2. Its sixth moment is \(O(q^3)\), since any index appearing exactly once has zero expectation and at most three distinct indices remain. Minkowski thus bounds the entire sixth moment by \(O_B(q^3)\) in the absence of a zero alias. The \(O_B(q^2)\) exceptional frequencies of this kind cost \(o(1)\) after division by \(p^6\).

A zero alias for a nontrivial output frequency requires a vector \(k=qj\), \(\|j\|_\infty=O_B(1)\), \(j\ne0\). This affects only \(O_B(1)\) frequencies. In a nonzero coordinate \(qj_i/p\to3j_i\), so the sinc coefficient tends to zero. Its contribution to the sixth norm is \(o_B(q)\), and the remaining terms have sixth norm \(O_B(\sqrt q)\). These finitely many frequencies also cost \(o_B(1)\) after normalization. The zero output frequency is omitted throughout. The integral size ratio \(3\) matters in this argument.

**Summing and removing the perturbation.** Averaging \(\sum_w|c_w|^6\) over \(\xi\) separates the three coordinates. In one dimension, ranging over residues and all aliases visits every integer \(|k|<Bp\) once. The Riemann sum converges to \(I_B=\int_\mathbb R |h_B(z)|^6\,dz\). Removing the \(O_B(q^2)\) exceptions changes the normalized coefficient average by \(o_B(1)\). From (3), with \(q^3/p^3\to27\),
\[
 \limsup_{p\to\infty}\mathbb E_{\mathrm{GL},u,J}V^J\le 162-27 I_B^3. \tag{4}
\]

Couple both roundings on the same affine curve. Write \(H\) for the number of labels moved by the perturbation. For each parameter and coordinate \(X\) is uniform mod \(q\). The phase \(pX/q\bmod1\) is a uniform \(q\)-mesh point. Its probability of being within \(\delta\) of a rounding boundary is \(O(\delta+1/q)\). Outside this event a change needs a circle displacement at least \(\delta/p\). The Fejér tail there is \(O(1/(B\delta))\), by integrating \(O(1/(Bp\|x\|^2))\) on the circle. Taking \(\delta=B^{-1/2}\) for large \(B\) and summing over three coordinates gives \(\mathbb EH/q=O(B^{-1/2}+1/q)\).

For the unperturbed list \(R^0\le6000\) and \(\sum_x(R^0-R^J)_+\le3q^2H\) by charging original triples with a moved slot. Pointwise positive losses of squares are at most \(2\cdot6000(R^0-R^J)_+\). Both lists have the same mean. Hence \(\mathbb EV^0\le\mathbb EV^J+O(B^{-1/2}+1/q)\), with an absolute constant for \(q/p\) near 3. First take \(p\to\infty\), then \(B\to\infty\). The integral of \(\operatorname{sinc}^6\) is the density at zero of a sum of six independent uniforms on \([-1/2,1/2]\), by Fourier inversion. Inclusion-exclusion on the unit cube gives
\[
 \int_\mathbb R \operatorname{sinc}^6 z\,dz
 =\frac1{5!}\sum_{j=0}^3(-1)^j\binom6j(3-j)^5=\frac{11}{20}.
\]
Dominated convergence gives the stated bound in expectation. Variance is nonnegative and the collision-free probability is \(1-O(1/q)\), so conditioning on distinctness preserves this asymptotic upper bound. Some collision-free frame attains it. Trimming \(q-3p=o(p)\) points only decreases the uncentered second moment, while the squared mean changes by \(o(1)\). This completes the proof.

### 1.3 Lower endpoint and verification of the constant

For completeness, set \(f=1_A,\ k=|A|\), and \(Q=f*f*1_{-A}\). Its Fourier magnitudes agree with those of \(R\), so its mean and variance are identical. On \(A\), \(Q\ge 2k-1\) by cancellation. Outside the at most \(k^2\) values \(2a-b\), its two positive summands pair under exchange, giving even counts. Thus \((Q-26)(Q-28)\) is nonnegative there, and at least \(-1\) everywhere. On \(A\) it is at least \((2k-27)(2k-29)\) for large \(k\). Averaging gives
\[
 V\ge-(\mu-26)(\mu-28)+[k(2k-27)(2k-29)-k^2]/N.
\]
At \(k/p\to3\) the terms tend to 1 and 108. This recovers the unrestricted lower endpoint. The numerical upper bounds for the finite instances in §3 can lie below 109 because this is a limiting inequality. [Original mixed-sum bound](../w7_unrestricted_cover/README.md)

| Fejér cutoff \(B\) | \(I_B\) | \(162-27I_B^3\), perturbed list |
|---:|---:|---:|
| 8 | 0.48454319 | 158.928424 |
| 32 | 0.53259862 | 157.920904 |
| 128 | 0.54558131 | 157.615276 |
| 512 | 0.54889100 | 157.534994 |
| limit | 11/20 | 157.507875 |

The verifier evaluates the constant by rational inclusion-exclusion and separately integrates the sinc power. It exhausts all \(11^6\) parameter sextuples for each of four sample weighted power-sum systems, including an affinely three-dimensional offset set. The solution counts are 6941, 2541, 121 and 11, all with equal parameter multisets. These small systems test the diagonal cancellations. The independent witness check enumerates integer triples without Fourier transforms. The research proof has not been independently refereed or formalized. [Verification code](verify.py) · Verification log

## 2. Two positive levels and geometric realizability

**Exact obstruction.** For every prime \(p>3\),
\[
 R(x)\equiv 1_{\{3a:a\in A\}}(x)\pmod3 .
\]
Indeed cyclically permuting the three slots has orbits of size three except for constant triples. The dilation by three is injective. Thus exactly \(k\) targets have residue 1.

**An exact two-level cover at \(k=3p\) is impossible for every prime \(p>3\).** Suppose there are no holes and at most two positive levels. The nonempty dilation \(3\cdot A\) and its nonempty complement force two levels by the congruence. Write their values as \(a\) on \(3\cdot A\), \(b\) elsewhere, so \(R=b+(a-b)1_{3\cdot A}\). At every nonzero frequency the cube identity gives
\[
 \widehat f(\xi)^3=(a-b)\widehat f(3\xi).
\]
Multiplication by 3 permutes the nonzero frequencies. On each orbit, either all magnitudes are zero, or iterating the recurrence gives \(|\widehat f|=\sqrt{|a-b|}\) throughout. The nonzero frequencies at which \(\widehat f\ne0\) form entire punctured lines: \(\xi\mapsto t\xi\) for \(t\in\mathbb F_p^\times\) applies the automorphism \(\zeta_p\mapsto\zeta_p^t\) to an integer-coefficient character sum. Their number \(s\) is divisible by \(p-1\). Parseval gives \(s|a-b|=Nk-k^2\). Taking the mean of the two-level identity gives \(k(a-b)=k^3-bN\). Substituting \(k=3p,\ N=p^3\) yields
\[
 s\,|27-b|=9(p^2-3).
\]
The off-diagonal level \(b\) is divisible by three. Dividing both sides by three shows that \(p-1\) divides \(3(p^2-3)\), hence divides 6. Only \(p=7\) remains among primes \(>3\).

At \(p=7\), \(k=21\) and the mean bounds \(b\le27\cdot343/(343-21)<29\). Also \(b\ne27\) since \(a\ne b\). Let \(d=9-b/3\), so \(1\le d\le8\). The identity becomes \(sd=138\). Since \(6\mid s\), \(d\mid23\), giving \(d=1,\ b=24,\ a-b=49,\ s=138\). There are \(138/6=23\) active projective normals, out of 57.

For an inactive normal its seven parallel plane occupancies are all 3 by one-dimensional Fourier inversion. For an active normal let them be \(H_0,\ldots,H_6\). They sum to 21, and their six nonzero Fourier coefficients all have magnitude 7. Inverting the squared magnitudes gives \(\sum H_i^2=105\) and \(\sum_iH_iH_{i+j}=56\) for each \(j\ne0\bmod7\).

Here is an elementary finite enumeration with all loop bounds specified. Choose the six bars \(0\le b_1<\cdots<b_6\le26\), put \(b_0=-1,\ b_7=27\) and \(H_i=b_{i+1}-b_i-1\) for \(0\le i<7\). Keep precisely the vectors passing the four integer tests above at \(j=0,1,2,3\); the other correlations follow by symmetry. Of the \(\binom{27}{6}=296010\) weak compositions, precisely seven survive, the cyclic shifts of \((9,2,2,2,2,2,2)\). The verifier below reproduces this complete enumeration.

There is also a short proof of its output. In \(\mathbb Z[\zeta_7]\) put \(z=\sum_i H_i\zeta_7^i,\ \pi=1-\zeta_7\). The quotient by \((\pi)\) is \(\mathbb F_7\), and \(7=\prod_{j=1}^6(1-\zeta_7^j)\) is a unit times \(\pi^6\): each quotient \((1-\zeta_7^j)/\pi\) is an algebraic integer of norm 1. Conjugation preserves the prime \((\pi)\). Since \(z\bar z=49\), the exponent of \(\pi\) in \(z\) is six, hence \(z\in7\mathbb Z[\zeta_7]\). This valuation uses only primality of \(\pi\) and its finite divisibility exponent for nonzero elements, the latter following by norms. In the integral basis \(1,\zeta_7,\ldots,\zeta_7^5\), the coefficients are \(H_i-H_6\); all \(H_i\) have the same residue \(r\bmod7\). Write \(H_i=r+7n_i\) with \(0\le r\le3\) and \(n_i\ge0\). The two sums 21 and 105 give \(\sum n_i=3-r\) and \(15=6r-r^2+7\sum n_i^2\). Thus \((r-3)^2\equiv1\bmod7\), forcing \(r=2\). Exactly one occupancy equals 9.

Finally sum the occupancies of the planes through any point \(x\), one for each projective normal. From the two plane types this sum is \(23\cdot2+34\cdot3\equiv1\bmod7\). Counting the same incidences by points of \(A\) gives \(8k+49\,1_A(x)\equiv0\bmod7\): a different point determines eight planes through \(x\), and \(x\) itself belongs to all 57. This contradiction closes the last prime. The exact obstruction requires no moment or plane cap.

**Allowing holes.** Suppose \(k/p\to3\), the hole density tends to zero, and at most two distinct positive counts occur at each prime. There is one positive count \(a\) on the \(k\) points of \(3\cdot A\) and one positive count \(b\) outside, apart from holes. All but \(k^2\) targets avoid repetitions, so \(6\mid b\) for all sufficiently large \(p\). The mean tends to 27 and the mass at \(b\) tends to 1, hence \(b<30\) eventually and \(b\le24\). It follows that \(ak/N\ge\mu-b\ge3-o(1)\), or **\(a\ge(1-o(1))p^2\)**. An ordered pair cap \(S\) gives \(a\le kS\), forcing \(S\ge(1/3-o(1))p\). The contribution of these \(k\) targets to the second moment alone grows at least as \((3-o(1))p^2\). Thus bounded variance, a bounded pair cap, or one uniform positive exponential moment each rules out an exact two-positive-level law with even vanishing-density holes. In particular an exact such law with power-saving holes and sub-Poisson variance is impossible.

**Limiting obstruction and its boundary.** A limiting two-atom law allows additional positive levels on a vanishing fraction of targets. The congruence obstruction alone permits such exceptions. Almost every ordered count is divisible by six, since at most \(k^2\) targets have a repeated-entry triple. For a zero-hole positive two-atom limit with uniform integrability of \(R^2\), let \(a<27<b\) be its atoms. The probabilities are fixed by the mean. Its variance is \((27-a)(b-27)\). Requiring at least 109 and strictly less than the permutation-aware Poisson variance 162 leaves exactly
\[
 (a,b)=(12,36),\ (18,42),\ (24,66),\ (24,72),\ (24,78),
\]
with variances \(135,135,117,135,153\). This follows by testing \(a=6,12,18,24\) and \(b\in6\mathbb N\). None has been realized asymptotically here. Variance below the *literal* Poisson value 27 is ruled out for all such sets. For comparison, the existing cap-60 hole obstruction gives \(\liminf h\ge(312-48m)/360\) at \(6\le m=c^3<6.5\). The extension in §1 concerns variance at \(m=27\). [Wave 7 hole inequality and benchmarks](../w7_unrestricted_cover/README.md)

## 3. Finite searches at \(c=3\)

### 3.1 Forty rounded frames per prime

Each run takes the first prime \(q>3p\), rejects rounded collisions, and retains \(t=0,\ldots,3p-1\) after checking the full curve. Each row contains 40 accepted uniform frames. The last three columns refer to the frame with least variance among those 40. The hole fraction of the selected frame is 0.00753 at 17, 0.00906 at 71 and 0.00970 at 101. These measurements give no evidence for a power saving in this construction.

| \(p\) | \(q\) | Rejected | Mean \(V\) | Mean holes | Best \(V\) | Its holes | Its peak |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 53 | 18 | 147.195 | 35.75 | 135.349 | 37 | 75 |
| 23 | 71 | 5 | 151.408 | 100.70 | 139.187 | 81 | 84 |
| 31 | 97 | 6 | 154.086 | 264.05 | 146.928 | 212 | 87 |
| 41 | 127 | 2 | 155.219 | 637.325 | 149.494 | 552 | 90 |
| 53 | 163 | 5 | 155.760 | 1415.425 | 152.913 | 1320 | 93 |
| 61 | 191 | 5 | 156.101 | 2192.65 | 152.954 | 2068 | 99 |
| 71 | 223 | 1 | 156.809 | 3516.575 | 153.470 | 3243 | 102 |
| 101 | 307 | 0 | 156.713 | 10242.425 | 155.209 | 9994 | 114 |

The upper limit in §1 follows from the proof for every large \(p\). Extrapolating the smallest of 40 samples would not establish it. Each record retains the frame, translation, points and the statistics of all 40 trials. [Constructor](rounded_curve.py) · [Frame records](rounded_witnesses.jsonl) · Log

### 3.2 Direct optimization for the admissible law on 12 and 36

Let \(U(x)\) count unordered triples of distinct entries and \(b(x)\) count unordered pairs of distinct entries after removing the point being changed. Inserting \(z\) increments \(U(x)\) by exactly \(b(x-z)\). For a cost function \(P\), the whole vector of insertion costs, up to the common constant, is
\[
 \sum_{t\ge1}\sum_x [P(U(x)+t)-P(U(x))]\,1_{\{b(x-z)=t\}}.
\]
This is a sum of correlations. The code evaluates every location by FFT, rounds to integers, checks the selected cost with a direct sum, and retains the old point on a tie. The two runs have identical starts and removal orders. The energy run minimizes \(P(s)=s^2\). The two-level run minimizes \(P(s)=\min((s-2)^2,(s-6)^2)+12\,1_{s=0}\). The extra weight penalizes holes in the distinct-triple support. The table always reports variance and holes for *ordered triples allowing repeats*. The last two columns give both measures of closeness to the proposed law.

| \(p\) | Exchanges attempted per run | Start \(V\) | Energy \(V\) | Energy holes | Two-level \(V\) | Two-level holes | \(R\in\{12,36\}\) | \(U\in\{2,6\}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 102 | 163.347 | 89.154 | 10 | 118.619 | 5 | .1708 | .2618 |
| 23 | 138 | 150.494 | 99.881 | 30 | 122.380 | 41 | .1874 | .2554 |
| 31 | 186 | 156.383 | 109.751 | 109 | 127.381 | 130 | .1976 | .2538 |
| 41 | 246 | 164.685 | 119.877 | 370 | 131.879 | 320 | .2053 | .2509 |
| 53 | 100 | 157.943 | 130.050 | 930 | 137.998 | 948 | .2134 | .2492 |
| 61 | 100 | 159.369 | 133.953 | 1488 | 140.346 | 1476 | .2147 | .2467 |
| 71 | 100 | 162.906 | 137.931 | 2473 | 144.378 | 2588 | .2175 | .2450 |

At \(p=71\), the two-level search puts 77,833 of 357,911 actual counts on 12 or 36. The hole fraction is 0.00723. Roughly three quarters of even the distinct-triple counts miss the requested atoms. A fitted variance close to 135 would conceal this failure. The final three primes have smaller per-point update budgets. The rows certify feasible values and do not estimate global minima. [Optimization code](field_search.py) · [Point sets](field_witnesses.jsonl) · Log

**Coverage-first comparison.** Start from the best hole result among the three saved Wave 7 \(3p\) runs at each prime. For one removed point, rank candidate replacements by summing three possible gains at the holes, using two base points, one base point with a doubled insertion, or the tripled insertion. Recount the union on a 24-location shortlist. Allow neutral moves and perturb two points at each restart. The \(p=17,19\) inputs were already covers and are credited to Wave 7. At \(p=23\) this pass removes four of six holes. At 29 it removes four of 36. A second pass tests two insertions jointly at 23 for 400 removal pairs. For each first insertion on a 96-location shortlist it evaluates every second location, accounting also for the mixed triples. It retains the two-hole witness. A further 18,000 single exchanges, increasing the weights of repeatedly uncovered targets, also finish at two. Independent unordered-triple enumeration certifies all four rows. [Single exchanges](cover_search.py) · [Witnesses](cover_witnesses.jsonl) · [Two-point search](two_exchange.cpp) · Two-point log · [Weighted search](weighted_cover.cpp) · Weighted search log

| \(p\) | Initial holes | Final holes | Final \(V\) | Final ordered peak |
|---:|---:|---:|---:|---:|
| 17 | 0 | 0 | 105.985 | 78 |
| 19 | 0 | 0 | 116.574 | 78 |
| 23 | 6 | 2 | 128.621 | 78 |
| 29 | 36 | 32 | 132.656 | 81 |

### 3.3 How much additional size bought full coverage?

Starting with the repaired \(3p\) rows where available, and the lower-hole result from §3.2 otherwise, add one point at a time. Rank insertions by the three possible gains, exactly test their union on a 12-location shortlist and stop at the first full cover. All rows below cover every target and have variance below \(6(k/p)^3\), the asymptotic permutation-aware random benchmark at the *actual* size. The pair and plane caps are exact counts, enumerating all projective normal directions for planes.

| \(p\) | \(k\) | Added above \(3p\) | \(V\) | \(6(k/p)^3\) | Pair / plane / triple |
|---:|---:|---:|---:|---:|---:|
| 17 | 51 | 0 | 105.985 | 162.000 | 6 / 10 / 78 |
| 19 | 57 | 0 | 116.574 | 162.000 | 6 / 11 / 78 |
| 23 | 70 | 1 | 133.528 | 169.146 | 6 / 10 / 78 |
| 29 | 91 | 4 | 151.178 | 185.388 | 6 / 12 / 93 |
| 31 | 99 | 6 | 139.259 | 195.421 | 6 / 12 / 84 |
| 41 | 135 | 12 | 178.627 | 214.191 | 6 / 13 / 102 |
| 53 | 178 | 19 | 185.312 | 227.292 | 6 / 14 / 108 |
| 61 | 207 | 24 | 204.781 | 234.462 | 6 / 14 / 120 |
| 71 | 244 | 31 | 211.851 | 243.526 | 6 / 16 / 120 |

The relative surcharge rises from \(1/23\) at 23 to \(31/71\) at 71. At 71 the resulting ordered count takes 64 distinct values. The exact-size two-hole witness at 23 has pair, plane and triple caps 6, 10 and 78. Thus the experiment isolates two different costs: a small finite enlargement can fill holes, but full coverage does not concentrate counts on two levels. Nothing in these sizes establishes an \(o(p)\) surcharge. The incidence file also gives the mass on *each* of the five candidate pairs of §2 for every stored optimum. [Growth search](grow_cover.py) · [Covers and repair paths](grown_witnesses.jsonl) · [Exact incidences](incidence.csv)

## 4. E1 · choices using the actual past

For the original fixed-depth, bounded-ratio, bounded-height construction let \(D_k\) be the re-encoded old residues and \(U_k\) the new finite row table. The necessary and sufficient condition is \(\|1_{D_k}*1_{U_k}\|_\infty=o(g(p_k))\) at every sufficiently late stage, \(g(x)=\log x/\log\log x\). Wave 7 proves the lower bound almost surely for independent terminal choices and a minimax bound for adversarial old inputs specified only by size. It also explains how the carry correction transports mixed peaks to integers. Neither argument establishes a lower bound for every actual history. [Wave 7, §§1–2D](../w7_theorem_l_frontier/README.md) · [Theorem L manuscript](https://hexagonmath.org/pdf/2612.00888v1)

**A sufficient algebraic invariant.** Suppose that in some admissible coordinates the old points at every plane, conditional on each *old* prefix, lie on at most \(s\) graphs \(y=P(x)\) of degree at most \(D<p\). Suppose all leading coefficients of *quadratic* graphs at all prefixes belong to a common set of size \(J\). If \(p-1>3J\), scale the ordinates of a three-parabola row by a single nonzero \(\lambda\) such that \(-\lambda a\) is outside that dictionary for each of the three branch coefficients \(a\). There are at most \(3J\) excluded scalars. The scaling preserves the row cover and its self-pair bound, and can equally be implemented by an invertible coordinate change.

For an old/new prefix pair and target plane \((h,v)\), a candidate branch solves
\[
 P(x)+\lambda a(h-x)^2+b=v
\]
where \(b\) is already determined by the new prefix. The polynomial is nonconstant: for degree two the leading coefficient survives, at smaller degree the new quadratic survives, and at larger degree the old leading term survives. Each choice gives at most \(\max(D,2)\) roots and each root fixes both points in the plane. Iterating over \(d\) planes bounds the entire mixed cap by \((3s\max(D,2))^d\), for arbitrary prefix-dependent shifts. A union of \(J'\) such old pieces in the same coordinates with a common dictionary costs a further factor \(J'\). For bounded \(s,D,d\) and \(J'=o(g(p))\), this suffices. It permits old graphs different from the new row. Same-characteristic univariate algebra supplies a deterministic choice even simultaneously over targets. I found no proof that re-encoding all earlier *integer* stages at the next prime preserves this invariant.

**Where such a choice fails.** An entire old graph \(y=-\lambda a x^2+\beta x+\gamma\) in one terminal fiber resonates with the corresponding new branch. Choose horizontal target \(h=\beta/(2\lambda a)\). The displayed polynomial is then constant in \(x\), so for its vertical target all \(p\) points contribute. The new vertical shift only changes that target. Fixed old and legal new prefixes supply the prefix target by addition. This proves a deterministic obstruction for a resonant slice when the orientation and slopes are fixed. Rotation, a new slope set, and nonresonant re-encoding are real freedoms.

**A coherent prime-power radix has its own all-histories obstruction.** Let \(m=\ell^e\) with \(\ell\) prime and \(e\ge2\). If a terminal row contains a density \(\eta\) subset of one full graph \(y=F(x)\) in \((\mathbb Z/m)^2\) for a polynomial over this ring, its same-stage ordered pair peak is at least \(\eta^2\ell^{\lfloor e/2\rfloor}\), irrespective of how the past chose \(F\). Write \(H=\ell^{\lceil e/2\rceil}(\mathbb Z/m)\), \(h=|H|\). On a coset \(x_0+H\), Taylor expansion truncates exactly after the linear term because \(H^2=0\). The graph on this coset lies in a translate of the size-\(h\) subgroup \(\{(t,F'(x_0)t):t\in H\}\). Some coset has at least \(\eta h\) retained points. Its ordered pair sums occupy at most \(h\) positions, proving the bound. Fixing the earlier prefix embeds it in a triangular stage. Invertible additive changes preserve the peak. In an ordinary base-\(m\) lift of fixed dimension, pairs at one group target have at most two raw digit sums in each coordinate, so at least a fixed fraction give one integer sum even before adding corrections. For fixed positive density this is at least order \(m^{1/3}\). This rules out this polynomial ring replacement as a way of maintaining coherence across scales. The published stages use prime fields with \(e=1\).

**Greedy experiment with actual re-encoding.** To test the changing-base issue directly at manageable size, use one plane and heights 0 through 16. At \(p\), the menu consists of the identity and 47 seeded invertible matrices applied to the three-parabola row. For each candidate compute the full mixed profile against the union of all previous *lifted integer sets*, reduced to distinct residues at the new prime. Minimize its maximum, breaking ties by the sum of squares. Lift the selected row using both internal carry corrections \(0,-p\), reduced modulo \(m=p^2\), and shifts \((1+j)m,\ 0\le j\le16\). The source row takes coefficients \(1,w,2w/(1+w)\) with \(w\) a nonsquare outside \(\{-1,-3,-1/3\}\). All self profiles were checked for full coverage and maximum at most 18. The mixed maxima of the selected rows were independently recalculated by direct integer addition of translated arrays. The average below is exactly \(|D|(3p-2)/p^2\). [Search](stage_search.py) · [All menu scores and winning matrices](stage_results.json)

| \(p\) | Old integers | Distinct residues | Mean load | Identity max | Menu median | Selected max |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| 23 | 952 | 469 | 59.40 | 66 | 65 | 64 |
| 47 | 2886 | 1744 | 109.74 | 125 | 125 | 122 |
| 97 | 7227 | 5510 | 169.24 | 200 | 200 | 196 |
| 197 | 16684 | 14351 | 217.80 | 267 | 266 | 261 |
| 397 | 36288 | 33521 | 252.88 | 315 | 318 | 312 |

At 397 selection saves three versus the identity. The finite loads have a large contribution from heights and a changing finite mean. One plane has no branching table of terminal shifts and the menu is sampled. These data certify neither a rate nor an obstruction for the sixteen-plane construction. No deterministic beat or all-histories lower bound for the original frontier follows from this sweep.

## 5. E3 · the threshold 24 and the two residue-density and coverage questions

### 5.1 24 is sharp for the tested moment information

Assume a global eventual cap \(K\) on ordered triples and eventual coverage. Write \(L=6\lfloor K/6\rfloor\). The established necessary inequality is
\[
 L\ge6,\qquad (\sqrt L-\sqrt6)^2\ge4.
\]
For \(K\le23\), \(L\le18\) and \(24-2\sqrt{108}<4\). For \(24\le K\le29\), \(L=24\) and the left side is 6. Levels above \(L\) can only occur on repeated-entry exceptions of density zero. The repository contains full Lean checks of the order-three conclusion and the general-order theorem, including 96 at order four. Statement and build records · Order-three independent compilation

For clarity, the short derivation at order three is as follows. With \(r=e^{-1/(2N)}\), \(f(z)=\sum_{a\in A}z^a\), put \(S=N^{-1/3}f(r^2)\), \(M=S^3\), \(X(\theta)=N^{-1/6}f(re^{i\theta})\). Counting all triples from \(A\cap[0,x]\) gives \(A(x)=O(x^{1/3})\). The repeated-entry target set up to \(x\) has size \(O(x^{2/3})\), so it has Abel density zero. Consequently \(6-o(1)\le M\le L+o(1)\). Norms below use normalized circle measure. For \(D_H=H^{-1}\sum_{j=0}^{H-1}z^j\), \(W=1-|D_H|^2\), Parseval gives \(\int W|X|^2\le S\). Ordered pair counts \(r_2\) satisfy \(r_2(n)^2\ge2(r_2(n)-1_{\{n\in2\cdot A\}})\). Their diagonal error in the normalized fourth moment is \(O(f(r^4)/N^{2/3})=o(1)\).

To bound the fourth-moment filter loss, append each \(a\in A\cap[0,H]\) to all ordered pairs with sums within \(H\) of \(n\). Then \(A(H)\sum_{|j|<H}r_2(n+j)\le(3H+1)\sup r_3\). The Fourier coefficients of \(|D_H|^2\) are at most \(1/H\) and supported at \(|j|<H\). Expanding and summing the first pair with weight \(r^{2n}\) bounds the normalized loss by \(e^{H/(2N)}(3+1/H)(\sup r_3)S^2/A(H)\). Thus \(\int W|X|^4\ge2S^2-o(1)\) in successive limits \(N\to\infty,\ H\to\infty\).

On the effective triple levels, \(r_3^2\le(6+L)r_3-6L\). For the removed sixth-moment mass evaluate the analytic function \(D_H(z)f(rz)^3\) at \(z=r\). Cauchy–Schwarz on its coefficients gives a squared circle norm at least \((1-r^2)D_H(r)^2 f(r^2)^6\), which divided by \(N\) is \(M^2+o_H(1)\) for each fixed \(H\). Thus \(\int W|X|^6\le(6+L)M-6L-M^2+o_H(1)\). Cauchy–Schwarz between the second and sixth moments forces a sixth moment of at least \(4M-o(1)\). Divide by \(M\) and maximize \(6+L-M-6L/M\) at \(M=\sqrt{6L}\) to obtain the claimed inequality. Full higher-order argument, §8

**A feasibility certificate at the first surviving cap.** Let \(Z_j\) be independent standard circular complex Gaussians of second moment 1, let \(a_j=(1/3)(1/3+1)\cdots(1/3+j-1)/j!>0\) with \(a_0=1\), and set \(G(z)=\sum_{j\ge0}\sqrt{a_j}Z_j z^j\) on the disk. On each smaller disk the series converges absolutely almost surely by summability of expected absolute terms. Gaussian pairing gives, for \(j=1,2,3\),
\[
 \mathbb E[G(z)^j\overline{G(w)^j}]=j!(1-z\bar w)^{-j/3}.
\]
For example the surviving pairings are the \(j!\) bijections of holomorphic to antiholomorphic factors. Thus the normalized constants of the three kernels are \(1,2,6\). Every positive semidefinite moment matrix legitimately obtained by testing these kernels or centered products of the Gaussian coefficients is realized by actual random variables, in every finite degree. Take a separate level label with probabilities \(2/3,1/3\) on 6 and 24. It has mean \(M=12\) and variance \(72=6M\), exactly the available sixth-moment budget at \(L=24\). This is a rational certificate for the level distribution; the kernel identities hold analytically. Consequently a dual certificate using only these normalized kernel identities, their valid positivity consequences, the pair permutation lower bound and the indicated scalar budget cannot exclude \(K=24\). The model does not impose convolution with the discrete integer set on the same probability space as the labels.

There is even strict sixth-moment slack in the source's simultaneous non-Gaussian model (\(C_3<5.032\), fourth ratio 2, sixth budget 6). The simpler Gaussian witness suffices for the feasibility question asked here. The source also proves that under cap 29 the level 24 has lower Abel density at least \(2/27\). The last scalar inequality for that density is sharp: assign probabilities \(19/27,6/27,2/27\) to \(6,18,24\). The mean is 10, the variance is 40, and the bound \(108P_{24}-36P_{12}\ge(M-10)^2+8\) is an equality. These are obstructions for specified relaxations. The true integer limsup could exceed 24. Existing simultaneous model and density inequality, §8 · Order-two certificate and its scope

### 5.2 Prior-art audit

| Primary source | Applicable statement and consequence |
|---|---|
| Grekos–Haddad–Helou–Pihko, 2003 | Maximum representation count at least six for an order-two basis. The theorem concerns pairs and a maximum. [Publisher](https://doi.org/10.1016/S0022-314X(03)00108-2) |
| Borwein–Choi–Chu, Theorem 1.1 | Positivity of every coefficient of a square gives supremum at least eight. Both full coverage and the square matter. A finite modification can change that supremum. [Author PDF](https://www.sfu.ca/~schoia/paper/erdos.pdf) · Local original-text audit |
| Erdős–Fuchs, 1956 | Obstruction to too small a remainder in a linear approximation to the cumulative pair representation count. A pointwise cap on triples does not supply that remainder. [Original paper](https://doi.org/10.1112/jlms/s1-31.1.67) |
| Cao-Labora–Rué–Spiegel, Theorem 1.2 | Positive limsup mean-square deviation from a positive constant for sorted representation counts. At order three an eventual ordered cap of 11 gives exactly one strictly increasing triple except on \(O(x^{2/3})\) repeated-entry targets and finitely many holes. The strict count is bounded even there. Its mean-square deviation from 1 would vanish. This recovers ordered 12 infinitely often. [Paper](https://arxiv.org/pdf/1911.12313) |
| Pilatte | Constructs an asymptotic basis of order three with the Sidon property on pairs. The cap controls a different convolution power. [Paper](https://arxiv.org/abs/2303.09659) |

The check covered the named original works, the repository's higher-order prior audit, and fresh searches using “order three”, “asymptotic basis”, “ordered representations”, “limsup” and “24”. I found no applicable published theorem in those sources giving ordered 25 or more for every asymptotic three-basis. This search does not establish priority for the repository's 24 or for the rounded-curve result. Existing higher-order audit

### 5.3 Modulo three and lower-density coverage

**Modulo three is finished.** The final theorem in the archived build says that if the upper natural density of holes in \(A+A\) is \(<5/54\) and some residue class mod 3 has \(\liminf A_b(x)/\sqrt{x}=0\), then \(r_2(n)\ge8\) for arbitrarily large \(n\). The archive contains the theorem, the independent rebuild ending in ALLDONE and its printed dependencies on the three standard axioms. The strict mod-4 threshold is \(1/64\). I checked the saved theorem and matched all 20 files listed in the mod-3 source hash manifest. This pass did not recompile Lean. The registry's line 80 describes a separate finite prefix experiment at \(N=88\). [Archive and theorem](../../RESIDUE-LOWER-BOUNDS.md) · [Build transcript](../../RESIDUE-LOWER-BOUNDS.md) · New hash check

**Lower density.** For an ordered pair cap \(C\ge1\) on all sums write \(a(x)=|A\cap[0,x]|\), \(S(x)=|(A+A)\cap[1,x]|\), and \(\alpha=\liminf a(x)/\sqrt x\). Counting all unordered pairs in the large truncation and ordered pairs in the half-size truncation gives
\[
 a(\lfloor x/2\rfloor)^2/C-1\le S(x)\le a(x)(a(x)+1)/2,\qquad
 \alpha^2/(2C)\le\underline d(A+A)\le\alpha^2/2.
\]
Indeed the cap places at most \(C\) half-truncation witnesses at one sum, and zero is omitted. The error terms vanish since \(a(x)^2\le(2x+1)C\). Thus positive lower density is exactly equivalent to \(\alpha>0\) at any fixed cap.

For even cap \(2g\), “at most \(g\) unordered representations including diagonals” is equivalent to the ordered cap, since at most one diagonal can occur at each sum. For \(C=2\), the classical infinite Sidon liminf-zero theorem gives zero lower density. At odd cap \(2g+1\), process \(a\) in increasing order and send it to \(3a+c(a)\), \(c(a)\in\{0,1\}\). At a saturated sum \(2a\) choose a nondiagonal pair \(b,2a-b\) with \(b<a\), and take \(c(a)=1-c(b)\). The color sum of that pair differs from the diagonal's \(2c(a)\) whatever the other color. Every saturated bin splits, other bins already satisfy cap \(2g\), and the three possible new sums for different old sums are disjoint. At least a third of the old lower density survives. In particular **\(\delta_{\rm low}(C)=0\) for \(C\le3\)** (cap 1 is immediate), and positivity at cap 4 or 5 is exactly the existence of an infinite \(B_2[2]\) sequence with \(\alpha>0\), the counterexample sought in Erdős problem 158. This is stronger than the one-way implication in the registry. Round 2 proof · [Erdős–Sárközy–Sós, Problem 9](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18)

The recorded uniform deficit in lower density is at least \(12388040486119/50000000000000\) at caps 4 and 5, and \(473745486119/75000000000000\) at caps 6 and 7. These follow by contraposition of Hesse's two hole-density implications. Neither is a sharp value for \(\delta_{\rm low}(4)\). The archives leave the general fixed-cap deficit at \(C\ge8\) and the limit as \(C\to\infty\) open. The four-table signed Ruzsa construction is closed by a model-specific deficit \(1/512-o(1)\) on its doubling window. Round 9 explicitly ended that chain. Hesse, Theorem 1.1 · Final registry-chain report

## 6. Reproduction and scope

Run these commands in this report's directory. All file outputs are local. The coverage-first search reads point coordinates from the archived Wave 7 JSONL. The two C++ searches are compiled in temporary subdirectories by the specified Python interpreter. The modulo-three check reads the old manifest and writes only the new check log.

~~~sh
PY=python3
"$PY" -B field_search.py > field_search.log
"$PY" -B rounded_curve.py > rounded_curve.log
"$PY" -B stage_search.py > stage_search.log
"$PY" -B cover_search.py > cover_search.log
"$PY" -B pair_repair.py > pair_repair.log 2>&1
"$PY" -B weighted_repair.py > weighted_repair.log 2>&1
"$PY" -B grow_cover.py > grow_cover.log
"$PY" -B incidence.py
"$PY" -B verify.py > verification.log
~~~

Each finite energy is an integer sum of squared counts. For a size-\(3p\) row, recover its exact variance as \((E_3-729p^3)/p^3\). The rounded-curve theorem is an asymptotic existence statement, the prime-power obstruction concerns a restricted radix, and the Gaussian construction certifies feasibility of the indicated moment relaxation. The general integer deterministic frontier, the optimal finite-field limiting variance, the two-atom limiting sumset law, and an improved unrestricted integer lower bound above 24 remain open here.

[Selected verification output](checked-output.txt)
