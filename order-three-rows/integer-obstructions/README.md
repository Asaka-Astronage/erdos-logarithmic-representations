# Integer discrepancies, repairs and carry obstructions

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. No improved asymptotic basis was obtained.

**Verdict. Zero Level-2 survivors.** The past-aware search reduced mixed peaks, and the ternary greedy rule covered every target through 100,000. Neither supplied a sublogarithmic growth theorem. The integer collision inequality detects fractional inputs, but the Hesse endpoint law has enough energy to satisfy it. The strongest construction-specific exclusion is for the cubic candidate. Its ordered triple counts reach \(\Omega(n^{1/12})\) infinitely often, even with its aperiodic perturbation.

All representation counts are **ordered, with repetitions**. Write \(K_h(X)=\max_{0\le n\le X}r_{A,h}(n)\) and \(g(X)=\log X/\log\log X\), with natural logarithms. Finite count profiles include zero. A fixed positive translation gives the equivalent asymptotic convention for a basis of positive integers. “Dead” below applies to the specific certificate or implementation tested. The two computational construction tests give no universal lower bound on what other deterministic algorithms can achieve.

The six hypotheses concern, respectively, choosing terminal shifts against a shared past, controlling the cost of the next integer repair, forcing positive-difference collisions, branching of binary carries, covering by perturbed cubic clusters, and compatibility of witness pairs across neighboring targets. The last four receive mathematical countertests in addition to the finite computations. Baselines and exclusions come from the graveyard, the unrestricted-cover frontier, and idea registry.

## 1. Past-aware terminal discrepancy at order two
**Hypothesis.** Once the earlier planes and the actual integer past are known, select one terminal shift per legal prefix to keep the mixed peak \(o(g(M))\). A natural sufficient condition would be a small-discrepancy rounding of the uniform fractional choice.

For the published stage, use the selected linear coordinates on \(V=(\mathbb F_p^2)^{16}\), \(M=p^{32}\). Let \(D\) be the re-encoded **union of all earlier integer stages**, reduced modulo \(M\), with duplicate residues removed. Work in the selected coordinates for both \(D\) and the new set. For a legal depth-13 prefix \(q\) and shift vector \(s\in\mathbb F_p^3\), write \(S_{q,s}=\{q\}\times\prod_{j=1}^3(\Gamma+(0,s_j))\), where \(\Gamma\) is the planar row. These three terminal coordinates are the established order-two construction. The exact multiple-choice integer problem is
\[
 \min t,\qquad \sum_s x_{q,s}=1,\quad x_{q,s}\in\{0,1\},\qquad
 \sum_{q,s} C_{v,q,s} x_{q,s}\le t\quad(v\in V),\qquad
 C_{\cdot,q,s}=1_D*1_{S_{q,s}}.
\]
The convolution is in \(V\). Fixed carry and height costs convert an all-stage little-oh bound here to the integer conclusion. With the good earlier choices, averaging \(C_{v,q,s}\) over \(s\) and summing over \(q\) gives \(O(1)\) per row. A sign between two alternatives has column \((C_{\cdot,q,s}-C_{\cdot,q,s'})/2\), centered at their midpoint. A favorable midpoint or a valid many-choice rounding is an additional requirement. [Stage definition, terminal block, and integer equivalence](../w7_theorem_l_frontier/README.md)

**Column audit.** A nonnegative column has mass \(|D||\Gamma|^3\). Its entries are at most six under the published line-fiber condition, so its support is at least that mass divided by six. Centering deserves its own check. If \(I\) old points are singletons under projection to the first 13 planes, they occupy \(I\) disjoint target-prefix fibers for each fixed \(q\). On each such fiber the signed difference is exactly half the difference of two translated product indicators. A nonzero vertical shift in one plane has overlap at most 12 with the original row. Equal slopes give no intersection, and each ordered pair of unequal slopes gives at most two roots. Thus **every pair of distinct shifts** gives support \(\gg I p^3\) and Euclidean norm \(\gg\sqrt{I p^3}\) for large \(p\). Other fibers cannot cancel these entries. For a uniform invertible coordinate change the expected number of ordered pairs of distinct old points colliding in projection is \(|D|(|D|-1)(p^6-1)/(p^{32}-1)\). At \(|D|\asymp p^{16}\), almost all old points are singletons with probability tending to one. This is a diagnostic for such coordinates, without an assertion about every admissible choice.

The elementary Beck–Fiala sparsity parameter is therefore large on these columns. The cube version of Banaszczyk gives a bound proportional to the maximum signed column norm times \(\sqrt{\log M}\). Scaling these columns down and then restoring their original units loses the desired gain. A generic Spencer bound based on the variable count is also large here. These are failures of direct estimates. The norms alone give no lower bound on the optimal coloring. [Banaszczyk’s theorem](https://doi.org/10.1002/(SICI)1098-2418(199807)12:4%3C351::AID-RSA3%3E3.0.CO;2-S)

**Full-target experiment at reduced depth.** It is impractical to enumerate \(p^{32}\) targets. The finite experiment uses two planes, one terminal shift, all three slopes in each planar row, fixed invertible shears, and every one of the \(p^4\) targets. The primes are 7, 11, 17, 23, 31. In the full experiment each newly selected table is decoded to integers with all eight internal carry corrections and heights 0 through 9, then fed back into the next stage. The primes and fixed coordinates are a finite stress test. They do not implement the depth-13 concentration hypothesis. A second feedback run uses only the uncorrected lowest-height integer points. A third test takes evenly spaced order statistics of the **actual full past residues** of each stage, to bring the mean to one. Only the first two are full-history feedback runs. The third controls for changing density.

Starting from the deterministic shift \(u^2+uv+v^2\bmod p\) at prefix \((u,v)\), visit each prefix and try **all** \(p\) shifts, minimizing the ordered pair (global peak, number of targets attaining it). Alternate the visit order for at most three sweeps. The search always evaluates the whole target objective. An independent multidimensional FFT agrees with the final integer load at every target. The final vertical fiber total is invariant under the shifts, giving the exact lower certificate \(\max_{\text{fiber}}\lceil\sum_y L(y)/p\rceil\).

| \(p\) | Targets | Full past mean | Full peak before → after | Fiber lower bound | Uncorrected past before → after | Mean-one subset before → after |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 14,641 | 799.47 | 843 → 832 | 815 | 43 → 39 | 7 → 5 |
| 17 | 83,521 | 1,658.86 | 1,763 → 1,736 | 1,691 | 67 → 60 | 8 → 6 |
| 23 | 279,841 | 2,831.35 | 2,967 → 2,947 | 2,864 | 98 → 90 | 9 → 6 |
| 31 | 923,521 | 4,148.30 | 4,366 → 4,332 | 4,198 | 121 → 109 | 9 → 7 |

At \(p=31\) even the mean-one control has minimum signed-column support 18,749 and minimum half-difference norm 68.99 over **all distinct shifts**. The corresponding full-history values are 866,469 and 3,098.45. In the mean-one control the optimized peaks divided by \(g(M)\) are 1.18, 1.29, 1.21, 1.34. Dividing by \(\sqrt{\log M}\) gives 1.61, 1.78, 1.69, 1.89. The constant 7 also bounds these four observations. This range cannot distinguish the asymptotic hypotheses. The large raw full-history peaks have a large unavoidable mean and should not be extrapolated to the full-depth theorem.

**Scope.** Dead as a direct discrepancy certificate or demonstrated scaling improvement. The open deterministic statement needs an extendible class of full-depth histories and a rounding or other choice with simultaneous error \(o(g(p))\) at all sufficiently late stages. Neither coordinate descent nor the singleton obstruction decides that statement. [finite experiment](stages.py) · [choices, column norms, means, lower bounds](stages.json)


## 2. Ternary minimum-potential repair directly on the integers
**Hypothesis.** Repeatedly repair the least hole at minimum global exponential cost. This defines an increasing family of sets, although a later repair may insert a small element. With \(0\) present, adding the hole itself is always feasible. Each step permanently covers at least one more initial integer, so an indefinitely continued rule gives a basis. The issue is the peak.

For \(x\notin A\) the exact update over the integers is
\[
 \Delta_x r_3(m)=3r_2(m-x)+3\,1_A(m-2x)+1_{\{m=3x\}}.
\]
All single-element repairs of \(n\) come from \(n-(A+A)\), from \((n-A)/2\) when integral, or from \(n/3\) when integral, retaining nonnegative new points. The objective is the increment of \(\sum_m(\exp(\theta r_3(m))-1)\) over **all** affected sums, even those above the stated interval. The exhaustive run evaluates every feasible \(x\) via a correlation and sparse overlap corrections. Floating-point scores within relative/absolute tolerance \(10^{-10}\max(1,|\min\text{ score}|)\) tie in favor of the smaller \(x\). Three comparison runs try evenly spaced ranks among candidates. Integer profiles are rebuilt from the final sets by a separate FFT. All four runs covered every integer from 0 through 100,000.

| \(N\) | Exhaustive \(K_3(N)\), \(\theta=.18\) | \(|A\cap[0,N]|\) | Mean \(r_3\) | \(K/\log N\) | \(K/g(N)\) | \(K/\sqrt{\log N}\) | Peaks with budgets 32, 32, 96 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 39 | 30 | 16.80 | 5.65 | 10.91 | 14.84 | 45, 45, 42 |
| 3,000 | 54 | 48 | 22.04 | 6.74 | 14.03 | 19.08 | 54, 60, 60 |
| 10,000 | 69 | 76 | 28.71 | 7.49 | 16.63 | 22.74 | 72, 87, 72 |
| 30,000 | 78 | 113 | 32.30 | 7.57 | 17.65 | 24.29 | 99, 96, 87 |
| 50,000 | 84 | 136 | 34.62 | 7.76 | 18.49 | 25.54 | 111, 102, 102 |
| 100,000 | 93 | 178 | 37.11 | 8.08 | 19.74 | 27.41 | 132, 114, 105 |

These are nested prefixes of each final set. The exhaustive run gives the same six peaks when measured **at the first time** the relevant interval is covered. Each peak also occurs in \([N/2,N]\). The comparison temperatures are .06, .18, .18. Exhaustive choice helps at 100,000. Its mean more than doubles over the displayed range. By counting triples, \(K_3(N)\ge\lceil |A\cap[0,N/3]|^3/(N+1)\rceil\), which gives 17 at the last endpoint. The measured mean already forces at least 38 there. A full prefix cover also requires \(\binom{|A\cap[0,N]|+2}{3}\ge N+1\). The repository's asymptotic lower benchmark is 24 infinitely often. Benchmark register

**Why the direct potential proof stalls.** Each addition at size \(s\) deposits exactly \(3s^2+3s+1\) ordered triples. It moves an entire translate of the old pair profile into the triple counts. Moreover, for fixed \(\theta>0\), even perfect coverage at load one yields potential at least \((e^\theta-1)(N+1)\) through \(N\). Applying \(K\le\theta^{-1}\log(1+\Phi)\) directly to that total cannot certify \(o(\log N)\). A growing temperature, or a bound on the number of targets near the current peak with a repair avoiding them, would require additional control. **Dead as tested.** There is no proof that the infinite greedy basis has any of the four proposed growth rates. [finite experiment](construct.py) · [every insertion and both checkpoint conventions](construct.json)


## 3. Rohrbach collisions with integer rounding of the difference profile
**Hypothesis.** Rounding every positive-difference occupancy to an integer costs energy. If coverage and a cap of eight leave less energy than that cost, the cap fails.

Let \(B=A\cap[0,X]\), \(b=|B|\), \(R=1_B*1_B\), and \(d_j=\#\{a:a,a+j\in B\}\) for \(j>0\). Double-counting \(a+b'=c+d\) as \(a-c=d-b'\) gives
\[
 E=\sum_n R(n)^2=b^2+2\sum_{j=1}^X d_j^2,\qquad
 \sum_{j=1}^X d_j=\binom b2.
\]
The diagonal \(d_0=b\) uses \(1_B^2=1_B\). The equality between sum and difference energies itself holds for weights. For \(y\ge0\) put \(J(y)=y^2+\{y\}(1-\{y\})\), the linear interpolant of integer squares. Among \(H\) integral bins with total \(T\), the minimum sum of squares is \(HJ(T/H)\), attained by distributing as evenly as possible. If \(R\ge1\) through \(X\) and \(R\le K\) everywhere, then
\[
 b^2+2XJ\!\left(\binom b2/X\right)
 \ \le E\ \le Kb^2+2\sum_{n=0}^X R(n)-2K(X+1)+(K-1)b. \tag{1}
\]
For the upper bound use \(R^2\le KR\) on the tail and \(R^2\le(K+2)R-2K\) on the covered prefix wherever \(R\ge2\). A count of one requires a diagonal, with defect \(K-1\) at at most \(b\) positions. A finite initial exception set changes the leading-scale bound by \(O(1)\) for fixed \(A,K\), including any early violations of the cap. This calculation uses the collision mechanism of Rohrbach's §3, equations (27)–(28). Rohrbach, Satz 6 and its proof

**Binary controls.** Caps in the table were checked for every sum through twice the largest element. The first four bases are archived extremal witnesses. The last three are successful greedy searches, best covered prefix in 32 reproducible starts at each cap, with a search horizon of 1,200. The 1,200 entry hits that horizon. These searches give lower bounds on feasible lengths. The last columns are the independent carry test in §4.

| Cap | Covered through \(X\) | (1) lower | Exact energy | (1) upper | Mean carry entropy, bits | Longest forced run |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 15 | 15 | 17 | 0.000 | 2 |
| 3 | 10 | 45 | 53 | 63 | 0.182 | 1 |
| 4 | 45 | 360 | 444 | 490 | 0.370 | 3 |
| 5 | 59 | 506 | 630 | 768 | 0.410 | 5 |
| 8 | 401 | 8,772 | 12,108 | 15,924 | 0.866 | 8 |
| 9 | 454 | 9,903 | 13,015 | 19,429 | 0.760 | 7 |
| 10 | 1,200 | 31,143 | 43,779 | 64,011 | 0.955 | 10 |

The known lengths 4, 10, 45, 59 use the all-sums cap and coverage starting at 1. Each supplied witness contains zero. Certified witness table · [Grekos, Haddad, Helou and Pihko](https://doi.org/10.1016/S0022-314X(03)00108-2) · [all seven sets](integrality.json)

**Fractional input test.** Take \(w_j=4^{-j}\binom{2j}j\), truncated at \(X\). Its self-convolution equals 1 through \(X\) by the binomial series and is at most 1 afterwards. At \(X=512\) its true sum energy is 576.17. Substituting \(b=\sum w_j\) into the integer lower bound demands 1,280.16. The same failure occurs at 32, 128 and 2,048. This is a genuine binary constraint.

**Hesse endpoint test.** The independent output law is \(R=2,8\) with probabilities \(2/3,1/3\), hence first and second moments 4 and 24. It supplies neither input bits nor difference counts. To test the projected inequality, suppose hypothetically that an input realizes the endpoint averages on ordinary long prefixes. The independent law has those averages almost surely. A density-zero set of bounded exceptional outputs does not change them. Then \(A(X)\sim c\sqrt X\), \(c=4/\sqrt\pi\). Indeed the mean 4 gives \(F(e^{-t})^2\sim4/t\), and the power-series Tauberian theorem for nonnegative coefficients gives the stated counting function. Consequently the input counting measure rescaled by \(1/\sqrt X\) on \([0,1]\) tends to \(c\,dx/(2\sqrt x)\).

One can strengthen the left side of (1) by rounding in **every macroscopic interval of differences**. The product of the rescaled measures gives the limiting number of pairs per integer at positive rescaled difference \(t\),
\[
 \lambda(t)=\frac{c^2}{4}\int_0^{1-t}\frac{dx}{\sqrt{x(x+t)}}
           =\frac{c^2}{2}\operatorname{arsinh}\sqrt{(1-t)/t}.
\]
For each fixed partition, Jensen gives the length times \(J\) of the bin average. Refining the partition gives the strongest lower coefficient obtainable by this binwise rounding, \(c^2+2\int_0^1 J(\lambda(t))\,dt\). For example, use nested dyadic partitions and integrability of \(\lambda^2\) to pass to the limit. The off-diagonal term here only counts \(j>0\). The diagonal contributes \(c^2\) separately.

The resulting coefficient is **23.4071** numerically. Its strict comparison needs no numerical quadrature. With \(t=\operatorname{sech}^2 u\), \(\int_0^1 u(t)^2\,dt=2\log 2\). Since \(J(y)-y^2\le1/4\), the coefficient is at most \(c^2+c^4\log 2+1/2<23.58\). The endpoint law already supplies \(24X+o(X)\) energy on \([0,X]\) alone. The full upper budget is \([24+8(c^2-4)]X+o(X)=32.744X+o(X)\). Thus the strengthened necessary inequality has slack even before using the positive tail energy. This compares the actual projected constraint with the endpoint model without assigning fictitious differences to that law.

**Scope.** Dead as a separation at eight. The integer correction is real. For a contradiction one would need, for instance, a lower bound on excess microscopic difference clustering *above* the binwise integer minimum, large enough to exceed the permitted full energy. No such estimate emerged. Hesse, theorem 1.1 and §7.2 · [calculation](integrality.py)


## 4. Carry entropy on sparse and general binary targets
**Hypothesis.** If every witness of a sparse target has a long carry chain, a transfer argument could force many different carry trajectories, hence more than four unordered witnesses. For a fixed target \(n\), record the whole carry-in mask \(c=(a+b)\mathbin{\mathrm{xor}} a\mathbin{\mathrm{xor}} b\) for each unordered representation. Measure Shannon entropy under uniform unordered witnesses. A forced run is the minimum, over all its witnesses, of the longest consecutive run of ones in \(c\). The last column in §3 takes the maximum of that minimum over the covered prefix. The cap-eight witness forces a run of length eight somewhere and its maximum entropy is two bits.

**Exact sparse-target counterexample.** The set \(\{2^j-1:j\ge1\}\) has global ordered cap two. Adding 2 to a pair sum leaves a sum of two powers of two, unique as an unordered pair by binary expansion, including equal exponents. Every \(2^m,\ m\ge2\), has precisely the two orders of \(1+(2^m-1)\). Their common carry chain has length \(m\) and their carry-word entropy is zero. This set only covers a sparse set of targets. It refutes the implication from forced run length to branching at a target.

**Transfer test on the endpoint model.** At every \(n\ge256\) there is a single legal carry word with at least four *distinct, nondiagonal unordered* decompositions. With at least three one-bits, splitting the one-bits gives at least \(2^3/2\) carry-free pairs. Otherwise the binary expansion below the leading one has a run of at least four zeros. Start a carry at the first zero with \(1+1\), propagate it along the other zeros with either orientation of \(1+0\), and absorb it at the following one with \(0+0\). Elsewhere take the target digits without carry. At least eight ordered assignments and thus at least four unordered pairs share that word. In the numerical interval 256 through 1,536 the smallest of the largest one-word capacities was eight unordered pairs.

Consequently either endpoint, 2 or 8 ordered representations, can be assigned independently at **every** sufficiently large target in the per-target carry relaxation, with entropy zero. No single shared set of input bits is asserted for this assignment. It identifies precisely the cross-target condition lost by this transfer test. The true Mersenne example independently verifies long chains with one shared binary input. **Dead for the proposed branching test.** A carry proof would have to couple which summands are reused at different targets. The existing long-run necessity for bounded bases and the digit-restricted results of Nešetřil–Serra have different hypotheses. Existing carry result · [Nešetřil–Serra](https://doi.org/10.4064/aa115-3-5) · [controls](integrality.json)


## 5. A ternary core of aperiodically staggered cubic clusters
**Hypothesis.** Use critical density \(N^{1/3}\) with an irrational cubic dilation and three adjacent choices per cluster. The shifts could fill small gaps while the cubic spacing restrains multiplicities. Specifically, put
\[
 b_j=\lfloor\sqrt2\, j^3\rfloor+
 \lfloor\sqrt2(j+1)\rfloor-\lfloor\sqrt2j\rfloor-1,\qquad
 A=\bigcup_{j\ge0}\{b_j,b_j+1,b_j+2\}.
\]
The extra phase is 0 or 1. The code evaluates every floor by integer square root. Let \(G\) be the longest run of holes through \(N\). The measured products \(G K\) use this gap convention.

| \(N\) | \(|A_N|\) | Holes through \(N\) | \(G\) | \(K_3(N)\) | \(G K\) |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 25 | 420 | 31 | 72 | 2,232 |
| 10,000 | 58 | 5,186 | 55 | 126 | 6,930 |
| 100,000 | 124 | 55,279 | 92 | 222 | 20,424 |
| 1,000,000 | 268 | 571,805 | 132 | 252 | 33,264 |

**Coverage obstruction.** The unordered triples of cluster indices contributing through \(N\) number at most \((\Gamma(4/3)^3/(6\sqrt2)+o(1))N\). Scale each index by \((N/\sqrt2)^{1/3}\) and integrate over the positive octant of \(x^3+y^3+z^3\le1\). Its volume is \(\Gamma(4/3)^3\), repeated indices contribute \(O(N^{2/3})\), and bounded offsets only change the cutoff by \(O(1)\). Each fixed index triple generates at most seven integers because its three offsets sum to 0 through 6. Hence the upper covered density is at most **0.587431**. The naive count of 27 ordered offset choices per ordered index triple conceals the loss.

**Peak obstruction and prior check.** Mahler's 1936 identity gives positive integer triples
\[
 (9t^4)^3+(3tm^3-9t^4)^3+(m^4-9t^3m)^3=m^{12},
 \qquad 1\le t<9^{-1/3}m.
\]
Their first coordinates are distinct. For any sequence \(b_j=\alpha j^3+O(1)\) with fixed \(\alpha>0\), the corresponding ordered triples of \(b\)'s land in a bounded interval about \(\alpha m^{12}\). The map \(j\mapsto b_j\) is eventually injective because successive cubic gaps grow. One can restrict to \(m/5<t<m/4\) to keep all three indices large and retain \(\gg m\) witnesses. Pigeonholing forces **\(r_3(n)\gg n^{1/12}\) infinitely often** in any set containing one such element for every sufficiently large index. For our exact \(b_j\) there are at most six possible target integers per \(m\). With \(m=8192\) the finite experiment verified 3,938 ordered witnesses across six targets, with at least 1,530 at a single target, using integer arithmetic. [Mahler, original paper, equation (2′)](https://carmamaths.org/resources/mahler/docs/040.pdf#page=3)

**Scope.** Dead for coverage and for peak control, including the small-gap completion criterion \(G K=o(\log N)\) for this core. A bounded perturbation cannot spread the inherited equal sums across enough targets. The polynomial exponent is inherited from Mahler. [Profiles and large integer witnesses](construct.json)


## 6. Wild card · forbidden words from compatibility of neighboring witness pairs
**Hypothesis.** At nearby sums \(n+j\), unordered witnesses form matchings, one for each reflection \(a\mapsto n+j-a\). A short endpoint word with several adjacent counts of eight might force incompatible matchings or an excessive cross-sum elsewhere. If even one word were forbidden for every globally capped binary set covering that window, the independent endpoint law would assign positive mass to an impossibility.

**Counterconstruction with a shared 0/1 input and a global cap.** Let \(w_0,\ldots,w_{L-1}\in\{2,8\}\) be arbitrary. Give target \(j\) exactly \(w_j/2\) private pairs, labeling all pairs by distinct indices \(i=0,1,\ldots\). Start with any finite old set \(B\subset[0,H]\) of cap at most eight. Choose \(D>2(H+L+1)\), \(v_i=D5^i\) and \(T>4(\max v_i+D+H)\). For pair \(i\) assigned to \(j\), adjoin \(T+v_i,T-v_i+j\). Its designated sum is \(2T+j\).

Every sum of two new elements has displacement from \(2T\) of the form \(D\sum_i e_i5^i+\delta\), with \(0\le\delta\le2(L-1)\) and signed coefficients in \([-2,2]\). Such signed signatures are unique, since the largest differing power exceeds the possible contribution of all smaller powers in their difference. Distinct signatures cannot be identified by their short offsets. The zero signature occurs precisely at designated pairs. Each nonzero signature specifies one unordered pair, including a possible diagonal. Thus every unintended new-new sum has at most two ordered representations. The old-new sums form disjoint translates of the old set, since the new elements are separated by more than \(H\). The choice of \(T\) separates the old-old, old-new, and new-new ranges. The union has global cap eight, preserves the old covered prefix, and realizes the entire desired word. For an old cap \(K\ge2\) the same proof gives cap \(\max(K,8)\).

The finite experiment checked all **510** endpoint words of lengths 1 through 8 and checked the off-window cap on every generated sum. It also adjoined the word \((8,2,8,8,2,2)\) to all seven real bases from §3. Since every fixed word has a genuine binary realization with a global cap, a finite-window **support exclusion** from these matching constraints alone cannot distinguish the endpoint process. The free translation leaves an uncontrolled gap between the old prefix and the new window. A density, relative-scale, or compulsory reuse argument is outside this counterexample's scope.

**Scope.** Dead by exact construction at every finite width. Separated witness insertion has prior art in Nathanson's inverse representation results on \(\mathbb Z\). Here the finite translation, ordered convention, off-window cap and preservation of an existing prefix make the scope of the countertest explicit. [Nathanson](https://arxiv.org/abs/math/0302091) · [word checks and finite bases](integrality.json)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 integrality.py
```
