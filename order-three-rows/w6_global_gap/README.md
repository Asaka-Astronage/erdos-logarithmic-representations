# Integer three-sum gaps and targeted planting

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note.

**11 December 2026.** No unconditional sublogarithmic basis emerged. The balanced-gap reduction is valid as written in earlier. Independent membership probabilities bounded away from one force a logarithmic gap-times-peak product on dyadic scales. For the regular pseudo-cube laws, every fixed-cap adaptive pruning has polynomial gaps. For planting against a single fixed near-basis, one planted index against two core elements can be controlled globally. The difficult term reduces to two distinct, small planted indices against one faraway core element. There are two positive iteration theorems. One covers strict Sidon cores with additive cost $O(\log n/\log\log n)$, and a deterministic epoch-shift construction covers arbitrary cores at multiplicative cost $O((\log\log n)^2)$. A future-block counterexample identifies the limit of the one-block guarantees. The counterexample does not settle existence of good choices under the sparse-hole hypothesis alone.

Write $r_{S,j}$ for **ordered** positive-integer representations, allowing repeats. $B_3[K]$ bounds **unordered** representations with repeats by $K$, so its ordered cap is at most $6K$. A gap is a run of missing integers, one less than the spacing between enclosing hits. $F(x)=\log x/\log\log x$ for large $x$. Use $1+g$ for a gap budget, including the case of full coverage. All logarithms in rates and data ratios are natural. The two starting arguments are Theorems C and D of the [earlier report](../w5_beyond_proof_h/README.md). See also its summary and the project graveyard.

## 1. Audit of the offset completion
Let $D_i$ consist of nonnegative integers supported on binary positions $i\bmod 3$, counting the units bit as position zero. Put $D=\bigcup D_i$. For a nondecreasing $g\ge0$ and fixed $L\ge3$, take the single set
$$
 A=\bigcup_{b\in C}\{b+d:\ d\in D,\ 0\le d\le g(Lb)\}.
$$
Assume that eventually $n-t=b_1+b_2+b_3$, $0\le t\le g(n)$, with every $b_i\ge n/L$.

1. Splitting the bits of $t$ gives $t=d_1+d_2+d_3$, $d_i\in D$, each at most $t$. Monotonicity gives $d_i\le g(Lb_i)$. Thus $n\in3A$, including when base elements coincide. The assumption $g=o(n)$ is unnecessary in this balanced statement.
2. Fix any ordered representation in $A$. Select a legal label $(b,d)$ for each entry, for instance the one with smallest $d$. All bases are positive and at most $n$. Hence every offset is in $D_G=D\cap[0,G]$, $G=\lfloor g(Ln)\rfloor$. For each ordered offset triple the core target is $n-d_1-d_2-d_3$. The ordered core tuple together with the offsets recovers the ordered integer tuple. This proves the more informative bound
$$
 r_{A,3}(n)\le\sum_{s=0}^{3G}r_{D_G,3}(s)r_{C,3}(n-s)
 \le |D_G|^3\max_{\max(1,n-3G)\le m\le n}r_{C,3}(m).
$$
Here the offsets may be zero and core counts at nonpositive targets are zero. For the precise label count in the first inequality one can additionally impose $d_i\le g(Lb_i)$ on each core witness. This formulation permits irregular core counts.
3. There are at most $\lceil(1+\lfloor\log_2 G\rfloor)/3\rceil$ free bits in any class for $G\ge1$. Hence $|D_G|^3\ll 1+G$, also at zero. With a nondecreasing envelope $f\ge1$, the bound is $O((1+g(Ln))f(n))$. This includes every combination of zero and nonzero offsets. A union $C\cup D$ would have different mixed terms and a different coverage argument. Here even a triple of shifted points has three underlying bases. No pair cap, local density, or choice of compatible witnesses across blocks is needed.
4. In general one can use any local menus $D(b)\ni0$. Coverage requires a witness with $t\in D(b_1)+D(b_2)+D(b_3)$. The same labelled convolution uses the union of all eligible menus below $n$. This is the actual role of balance. A common menu representing every gap $0,\ldots,G$ by three offsets needs at least $G+1$ ordered offset triples by counting. This certifies the order of the **menu count**, not optimality of the pointwise representation bound for each core.
5. If only $j\in\{1,2,3\}$ slots are guaranteed large enough, splitting the gap digits into $j$ position classes gives $O((1+g(Ln))^{3/j}f(n))$ by the same proof. For ordinary gaps alone, $g=o(n)$ makes the largest base at least $n/6$ eventually. Attach all offsets $0,\ldots,\lfloor g(6b)\rfloor$ to each base and put the whole gap on that largest slot. The resulting bound is $O((1+g(6n))^3f(n))$. Thus bounded ordinary gaps suffice for a bounded-multiplicity completion of a $B_3[K]$ core. Ordinary $o((\log n)^{1/3})$ suffices for sublog with fixed $K$. The linear-cost proof for growing gaps uses the menu condition above.

A balanced $B_3[K]$ example with $g=o(\log n)$ would answer Erdős's sublogarithmic basis question at order three and refute the order-three case of Táfula's Conjecture 1.6. It need not give a bounded-representation basis if $g$ grows. For ordinary $o(\log n)$ gaps without the menu or balance condition, this implication has not been established here. A deterministic gap bound is a covering property. It implies no particular stochastic negative-correlation condition. [Erdős, p. 132](https://www.renyi.hu/~p_erdos/1956-17.pdf#page=6) · [Táfula, Theorem 1.3 and Conjecture 1.6](https://arxiv.org/html/2405.01530v3)


## 2. An independent-set product barrier
**Theorem 1.** Include integers of $[1,2N]$ independently with arbitrary probabilities $p_i\le q<1$, where $q$ is fixed. Write $B=\sum p_i$, $D=1+B^3/N$, $U=\max(1,\max_{m\le6N}r_{C,3}(m))$, and $G$ for the longest ordinary run of misses inside $[N,2N]$. With probability tending to one,
$$
                     (1+G)U\gg_q\log N.
$$
For a single infinite product law the assertion holds almost surely on all sufficiently large dyadic scales. When $D=o(\log N)$, the proof gives $G\gg_q\log N/D$ and at least $N^{1-o(1)}$ individual holes if $D=o(\log N)$. Replacing ordinary gaps by balanced gaps only strengthens the obstruction. A fixed finite set of exceptional membership probabilities, even forced points, is allowed as described below.

*Proof.* A witness is a multiset of size three and its inclusion costs the product over its **distinct** vertices. The sum of these costs over all witnesses is $O(B^3+B^2+B)$, by expanding the three possible equality types. Cut the target block into $J\asymp N/\ell$ disjoint windows of length $\ell$, discarding a remainder. Let $\mu_j$ sum the costs at sums in window $j$. Harris's inequality on the decreasing avoidance events gives
$$
 \Pr(j\text{ empty})\ \ge\prod_{e}(1-p_e)\ \ge e^{-c_q\mu_j}.
$$
Jensen gives $\mathbb E H\ge J\exp(-O_q(\ell D))$ for the number $H$ of empty windows. The repeated-summand witnesses are included.

For concentration, resample coordinate $i$. If it flips, at most $O((1+S_i)^2)$ disjoint windows can change status, where $S_i$ counts other selected elements. This counts sums using $i$ once, twice or three times. The flip is independent of $S_i$ and has probability at most $2p_i$. Efron–Stein gives
$$
 \operatorname{Var} H\ll B(1+B)^4
$$
since the factorial moments of $S_i$ up to order four are bounded by the corresponding powers of $B$. This bound does not require disjoint witness supports across windows.

If $D$ is at least a small fixed multiple of $\log N$, Chernoff gives $|C|\ge B/2$ except with probability $e^{-\Omega(B)}$, and $U\ge |C|^3/(6N)$ suffices. Otherwise choose $\ell=\lfloor c\log N/D\rfloor$, with $c$ small and use the mass case whenever this quantity is less than two. Then $\mathbb E H\ge N^{1-1/20}/O(\log N)$, while $\operatorname{Var} H\ll N^{5/3}(\log N)^{5/3}+1$. Chebyshev gives failure $O(N^{-\eta})$ for an absolute $\eta>0$. Whenever $B^3/N\ge1$, Chernoff and averaging again give $U\gg D$; for smaller $B$, $U\ge1$. At $\ell=1$, $D=o(\log N)$ gives the stated count by the same variance bound. The failure estimates sum on dyadic $N$. The peak at $6N$ is deliberate, since global nondecreasing envelopes are tested at a fixed multiple of the gap scale. A finite forced prefix can be conditioned on: for large targets each witness still uses a nonexceptional vertex, the total cost is $O((1+B)^3)$ with a prefix-dependent constant, and the same resampling bound applies. ∎

**Regular pseudo-cubes.** For $p_i\asymp i^{-2/3}(\log(2i))^{\alpha/3}$ at large $i$, $0\le\alpha<1$, $B^3/N\asymp(\log N)^\alpha=\Lambda$. The expected distinct-triple count on a dyadic target block is $\asymp\Lambda$. For the lower bound restrict all three summands to fixed proportions of the target. For the upper bound use twice the convolution estimate $\sum_{x=1}^{t-1}x^{u-1}(t-x)^{v-1}\ll_{u,v}t^{u+v-1}$, $u,v>0$, which follows by splitting at $t/2$. Repeats add $O(1)$. Theorem 1 gives actual empty runs of length $\gg\log N/\Lambda$.

There is a matching upper gap order, even with balance constant 10. At $m\in[N,2N]$ take distinct triples with all variables in $[m/4,m/2]$. There are $\asymp N^2$ unordered witnesses per target (an open patch around the barycentre suffices). For a window of $\ell$ consecutive targets the mean is $\gg\ell\Lambda$. Distinct witnesses sharing one or two vertices give Janson dependency sum
$$
 O(\ell^2(N^3\rho^5+N^2\rho^4)),\qquad \rho\ll N^{-2/3}\Lambda^{1/3}.
$$
Fix the two sums and shared variables, then choose the free entries to get these bounds. For polylogarithmic $\ell$ the error tends to zero. Janson and a union over starting points give no empty window for $\ell=\lceil K\log N/\Lambda\rceil$ with failure $O(N^{-2})$ for large fixed $K$. Include adjoining dyadic blocks, or start the windows $O(\ell)$ earlier, for backward endpoints. The witness is still balanced at the endpoint. In the classical law $p_i=i^{-2/3}/3$ the much sharper almost-sure ordinary spacing limsup divided by $\log n$ is $3^3 3!/\Gamma(1/3)^3$. [Cilleruelo–Deshouillers, Theorem 1](https://www.numdam.org/item/AIF_2017__67_4_1725_0/)

**Constant-intensity peak.** For the regular law at $\alpha=0$, the unpruned ordered block maximum is $\Theta(F(N))$ almost surely on sufficiently large dyadic blocks. Here are details since a Poisson limit at each fixed threshold does not imply this assertion.

*Upper bound.* At a fixed target $m$ each of $x+y=m$ and $2x+y=m$ has bounded-degree witness graph on distinct entries. The expected number of edges is $O(m^{-1/3})$ by the same split convolution (for $2x+y$ split at $x=m/4$). A large fixed matching of size $k$ costs $O(m^{-k/3})$ in the first moment. A maximal matching covers all edges by its endpoints, so the counts are uniformly bounded almost surely for $k>6$, with diagonals added separately. In the triple hypergraph at $m$, the number of distinct witnesses using a fixed vertex is now bounded by the global pair maximum. A matching of size $k$ costs at most $M^k/k!$ for an absolute upper bound $M$ on the unordered distinct-witness mean. Take $k=\lceil 4F(N)\rceil$ and sum over a dyadic block and then over dyadic $N$. Each maximal-matching edge meets at most a bounded random number of other edges. Repeated triples are bounded by the $2x+y$ result.

*Lower bound.* Use only the balanced distinct witnesses above. For one or two distinct targets their counts are within $O(N^{-1/3})$ in total variation of independent Poisson counts with the respective exact means in a fixed interval $[c,C]$, $c>0$. Indeed apply the Arratia–Goldstein–Gordon point-process bound to witness indicators and aggregate by target. With overlapping supports as neighborhoods, $b_3=0$, $b_2\ll N^3\rho^5+N^2\rho^4$, and $b_1\ll (N^3+N^2)\rho^6$, including the self terms. At $k=\lfloor F(N)/20\rfloor$ each marginal Poisson tail is $N^{-1/20+o(1)}$, uniformly by Stirling. For the count of targets attaining $k$, off-diagonal covariances are $O(N^{-1/3})$. The variance divided by the squared mean is $O(N^{-1/3+1/10+o(1)})+N^{-1+1/20+o(1)}$. Chebyshev and dyadic summation finish. Thus the constant-intensity product is at least of order $\log^2 N/\log\log N$. [Arratia–Goldstein–Gordon, Theorem 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf)

**Quantifiers and pruning.** Independent thinning with uniformly subunit resulting probabilities falls under Theorem 1 directly. Any deletion, including an adaptive one, inherits the parent's empty runs and its individual holes. For bounded parent intensity every nonempty capped subcore therefore still pays an $\Omega(\log N)$ gap budget. For growing $\Lambda=o(\log N)$ it inherits $N^{1-o(1)}$ holes and $\Omega(\log N/\Lambda)$ gaps. If it keeps a constant fraction of the parent's size, mass supplies the other factor. If a pruning retains much less mass, multiplying the inherited gap by the **parent's** peak is invalid. A further deterministic test for the retained size $s$ is $1+G\gg N/(1+s^3)$, by counting occupied targets. In particular $s\ll(N/\log N)^{1/3}$ suffices for a logarithmic gap. The two elementary tests alone leave an intermediate regime. The following container argument closes it for the regular sparse parents.

**Theorem 1b (arbitrary fixed-cap pruning of a regular sparse parent).** Suppose the independent parent has $p_i\le M^{-2/3+o(1)}$ throughout each dyadic interval $[M,2M)$. Fix any $K$. Almost surely **every** $B_3[K]$ subset $S$ of that parent, including one selected after seeing the entire realization, satisfies $S(X)\ll X^{1/3-\xi}$ for some $\xi=\xi(K)>0$. Thus every such pruning has polynomially long ordinary gaps on all large dyadic blocks. This applies to all the constant and logarithmically boosted regular laws above. For $K=1$ and a uniform fixed-size sample of size $N^{1/3+o(1)}$, the much sharper known extremal exponent is $1/5+o(1)$. [Dellamonica et al., Theorem 6](https://users.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf)

*Proof for every fixed $K$.* Translate a shell of length $M$ to $[1,M]$, which preserves equal triple sums. Set $s=K+1,\ r=3s$. Form a simple $r$-uniform hypergraph with one edge per set that can be partitioned into $s$ disjoint triples of equal sum. Every $B_3[K]$ set is independent. The following details give the codegree and supersaturation estimates needed for the container theorem.

For $V\subset[1,M]$, the number of ordered solutions before excluding repeated entries is
$$
 \sum_m r_{V,3}(m)^s\ \ge (3M)^{1-s}|V|^{3s}.
$$
The system of $s-1$ independent linear equations has dimension $2s+1$. Imposing any equality $x_i=x_j,\ i\ne j$, cuts that dimension by one: row-span vectors are constant within each triple, whereas a coordinate difference is not. A rank calculation, choosing free integer coordinates, bounds all repeated-entry solutions by $O_s(M^{2s})$. Each surviving edge has at most $r!$ orderings. In particular $e([M])\asymp M^{2s+1}$ and the average degree $d\asymp M^{2s}$. The upper edge bound follows from the same free-coordinate count.

If $j$ vertices are fixed, assign them to labelled slots in $O_s(1)$ ways. If no triple is fully fixed, the remaining system still has rank $s-1$; each triple has a free variable to set its sum. If $t\ge1$ triples are fully fixed, consistency fixes the common sum and leaves $s-t$ independent equations on the other triples. Thus
$$
 \Delta_j\ll_s M^{2s+1-j+\max(0,\lfloor j/3\rfloor-1)} .
$$
Choose $2/3<b<2s/(3s-1)$ and $\tau=M^{-b}$. For $2\le j\le r$,
$$
 {\Delta_j\over d\tau^{j-1}}\ll M^{-(1-b)(j-1)+\max(0,\lfloor j/3\rfloor-1)}\ll M^{-c_s}
$$
for some $c_s>0$. Indeed the maximum of $\max(0,\lfloor j/3\rfloor-1)/(j-1)$ is $(s-1)/(3s-1)$. Saxton–Thomason Corollary 3.6 now applies with $\epsilon=M^{-\kappa}$, $0<\kappa<\min(c_s,1)$: their normalized codegree function is bounded by a constant times the sum of the displayed ratios. It covers every independent set by a collection with log cardinality $O_s(M^{1-b}(\log M)^2)$, each container spanning at most $\epsilon e([M])$ edges. [Saxton–Thomason, Corollary 3.6](https://arxiv.org/pdf/1204.6595#page=14)

Choose $0<\eta<\min(\kappa/(3s),b-2/3)$. The supersaturation estimate forces each container to have fewer than $M^{1-\eta}$ vertices for large $M$. Its expected intersection with the parent is at most $M^{1/3-\eta+o(1)}$. Chernoff bounds the probability of intersection at least $M^{1/3-\eta/2}$ by $\exp(-\Omega_\eta(M^{1/3-\eta/2}\log M))$. This dominates the number of containers since $1-b<1/3-\eta/2$. Sum the failure probabilities over dyadic shells. Every pruned prefix then has $S(X)\ll X^{1/3-\eta/2}$ by geometric summation. There are only $O(N^{1-3\eta/2})$ occupied targets in $[N,2N]$, forcing a run $\gg N^{3\eta/2}$. ∎

This argument does not treat growing $K=K(N)$, an arbitrary parent concentrated on preselected high-probability sites, or all laws defined only by one expected count. In those settings the inherited-gap and mass tests above are still available where their hypotheses hold.

Arbitrary independent marginals can encode any proposed deterministic core exactly with probabilities zero and one. Even with strictly interior probabilities one may choose summable error probabilities relative to its indicator, so exact agreement has positive probability. Thus an almost-sure universal barrier for *all* independent laws would already imply the deterministic barrier. The restriction $p_i\le q<1$ in Theorem 1 is material. Likewise pruning the full set can select an arbitrary deterministic $B_3[K]$ set. The word “independent” by itself does not settle the deterministic problem. Ordinary symmetric LLL with full membership-variable supports gives a complete graph for window-hole tests in the interval model (every target has a witness using 1). The logarithm in its sufficient test does not establish necessity. Harris even permits an empty lopsided graph for holes alone, since avoiding a hole is increasing. Controlling simultaneous overload is the missing condition in that argument.


## 3. Deterministic candidates and the literature on gaps
For any positive core, a block $[N,2N]$ with longest run $G$ contains at least $\lfloor N/(G+1)\rfloor$ hits. Consequently $(G+1)(1+C(2N)^3)\gg N$. For $C(2N)=N^{\gamma+o(1)}$, $\gamma<1/3$, this forces a run $N^{1-3\gamma-o(1)}$ in **every** such block. A balanced sublog gap with bounded counts would require essentially cube-root density at every scale. Even a density-one triple sumset says little about longest runs.

- **Digit splitting.** In base $b\ge2$, partition positions by residue modulo three and allow all digits on each part in a separate set. One term of each colour covers every integer, with zero permitted or with a fixed shift of all labels for positive summands. In the uncoloured union a target having digit 1 at $k$ positions $0,3,\ldots,3(k-1)$ and zeros elsewhere has at least $3^k$ ordered representations: assign each 1 to any of three slots of that same colour. Its size is $\asymp b^{3k}$. For any fixed partition of digit positions into three classes, at least one class has at least one third of the positions through each cutoff; assign its digits independently to obtain polynomial peaks along a sequence of targets. The unique prescribed-colour representation gives no upper bound on the full representation function.
- **Cassels and Ruzsa.** In the Cassels construction presented by Nathanson, the finite block $C(v,L)$ includes $hg^h+\ell g^{h-1}$ for $0\le\ell<Lg$. At $h=3$ the shifted blocks used for the basis lie at height $O(g^3)$ with fixed $L$. The progression of length $\asymp g$ has only $O(g)$ possible three-sums, hence an ordered peak $\gg g^2$. Supersequences containing those blocks inherit the peaks. Cubic growth of a general sequence alone would not prove this conclusion. Ruzsa's *A just basis* controls the mean square in order two. Every integer two-basis has $\gg\sqrt X$ points below $X$, forcing a triple peak $\gg\sqrt X$ below $3X$. [Nathanson, Lemmas 3–4 and Theorem 9](https://arxiv.org/pdf/0905.3144) · [Ruzsa](https://doi.org/10.1007/BF01302934)
- **Cyclic algebraic rows.** For the native Bose–Chowla $B_0$ in $\mathbb Z/(p^3-1)$, a $k$-translate union $B_0+T$ has short backward gaps $g$ only if $3B_0+(3T+[0,g])$ covers. earlier applies the uniform splitting estimate from study 4: for $u$ distinct tests the missed fraction is $(5/6)^u+O(u2^u/\sqrt p+u^2/p)$. This is positive for $u\le(\log p)/10$ and large $p$, so $(1+g)|3T|\gg\log p$. For $k=o(p)$ the row has $\gg kp$ elements by the bounded intersections of distinct translates, and therefore a peak $\gg k^3$. Since $|3T|\le k^3$, the native gap product is $\gg\log p$. This imports the finite splitting estimate only. Integer representatives alone miss every missing residue. A union across scales includes other sums that can fill such residues or raise the peak. Neither modular gap control nor a modular obstruction transfers automatically to that union. [study 4 splitting estimate](../w4_bose_chowla/README.md) · [Bose–Chowla argument](https://arxiv.org/abs/2104.12711)
- **Singer and polynomial sets.** The classical Singer difference set has $q+1$ elements at scale $q^2+q+1$ and therefore an integer triple peak $\gg q$. Order-three Singer-type constructions are a different finite $B_h$ family. Their diameter and cyclic uniqueness do not control missed intervals in an infinite integer union. The finite polynomial moment curve $(t,t^2,t^3)$ over $\mathbb F_p,\ p>3$, has unordered triple uniqueness by Newton identities. In coordinates with first power sum fixed, the remaining coordinates describe split cubics, not every monic cubic. A vector box or a prescribed order of digit coordinates supplies no ordinary integer longest-gap estimate on its own. In particular, for an integer encoding with $t$ the least significant base-$p$ digit, missing a vector does not even exclude an integer until the incoming carries have been dealt with. [O'Bryant, finite Bose–Chowla and Singer families](https://arxiv.org/abs/2308.12406)
- **Dense infinite $B_h$ sequences.** Cilleruelo–Tesoro construct an infinite $B_3$ of exponent $\sqrt5-2$, extending Ruzsa's density construction. For that sequence the counting obstruction above gives gaps $\ge N^{7-3\sqrt5-o(1)}$. Cilleruelo–Kiss–Ruzsa–Vinuesa give $B_3[K(\varepsilon)]$ sets with counting function $\gg x^{1/3-\varepsilon}$. A *lower* bound for a counting function does not force short gaps or prove large gaps. Bounded ordinary triple-sum gaps for a strict $B_3$ would already contradict the conjectured vanishing lower limit of $C(x)/x^{1/3}$; for growing $o(\log x)$ gaps that density inference is weaker. [Cilleruelo–Tesoro](https://arxiv.org/abs/1206.3087) · [Cilleruelo–Kiss–Ruzsa–Vinuesa](https://arxiv.org/abs/0911.2870) · [Helm on the $B_3$ density problem](https://www.sciencedirect.com/science/article/pii/S0022314X96900694)
- **Integer Sidon three-bases.** Pilatte solved the Erdős–Sárközy–Sós question about pair uniqueness and three-sum coverage. His parameter $c=0.35$ and the degree block at heights $X=q^{k^2+O(k)}$ give $X^{0.35-o(1)}$ distinct elements by counting irreducibles and injectivity. Thus some triple peak below $3X$ is $X^{0.05-o(1)}$. Cilleruelo's integer $B_2[2]$ three-basis likewise asserts a pair cap. The complete fixed-order logarithmic theorem is available for ordered representations with repeats from Táfula. The December sublogarithmic preprint concerns order two. [Pilatte, §3](https://arxiv.org/html/2303.09659v3) · [Cilleruelo](https://doi.org/10.1112/plms/pdv050) · [Táfula](https://arxiv.org/html/2405.01530v3) · [Order-two preprint](https://hexagonmath.org/2612.00888v1)

**What upper bound can actually be justified?** There is no nontrivial universal sublinear bound for *every* infinite $B_3$: for example a sufficiently lacunary sequence of powers has unique three-sums and linear gaps between successive occupied scales. The interesting question is existential. I found no published optimal longest-gap rate for a specified fixed $K$, and no published sublogarithmic balanced example. The paper giving an exact logarithmic gap constant treats an unbounded-multiplicity random core. The following elementary benchmarks give explicit quantifiers for the existential problem.

**Proposition.** For every $\varepsilon>0$ there is a finite $K=K(\varepsilon)$ and an infinite $B_3[K]$ with balanced backward gaps $O_\varepsilon(n^\varepsilon)$. For $K=1$ the same method gives $O_\varepsilon(n^{1/2+\varepsilon})$. Neither is claimed optimal.

*Proof.* Take independent $p_x\asymp x^{a-1}$, $0<a<1/3$, with $p_x<1$. In the balanced Janson calculation take $\ell=\lceil K_0 N^{1-3a}\log N\rceil$. The mean is $\gg K_0\log N$ and the overlap bound is $O((\log N)^2(N^{-a}+N^{-2a}))$. A union bound works for sufficiently large $K_0$. For pairs $x+y$ and $2x+y$ the distinct-witness mean is $O(m^{2a-1})$. For distinct triples it is $O(m^{3a-1})$ by convolution. The fixed-size disjoint-matching argument of §2 gives uniformly bounded counts almost surely: choose fixed matching sizes so the respective powers are summable, then use the pair bound for the vertex degrees in triples. A realization with finite cap supplies a fixed $K$ for this choice of $a$. Choosing $1-3a<\varepsilon$ proves the first assertion. For $a<1/6$, cancel common entries in any nontrivial equal-three-sum relation, retaining at most six distinct variables with nonzero integer coefficients of absolute value at most three. At largest variable $\asymp N$, prescribe the other variables first. The equation fixes that variable and its membership costs $O(N^{a-1})$. The sum of the other joint probabilities is $O((1+N^a)^5)$ by independence on distinct variables. The expected number of reduced collisions is thus summable over dyadic $N$. Almost surely removing a finite prefix removes all collisions, preserving eventual balanced coverage. Take $a$ just below $1/6$. ∎


## 4. Reproducible integer experiments
All counts below use actual positive integers. The block is $[\lceil N/2\rceil,N]$. $G$ is the longest missing run clipped to the block. $G_{10}$ is the maximum over block targets $n$ of the minimum backward distance to a sum with all three entries $\ge n/10$, allowing the sum to lie before the left boundary. Infinity means some target admits no such past sum. $R$ is the maximum ordered triple count **in the block**. The raw file includes hole counts and $G/\log N$ on every row.

| Core | $N$ | Size through $N$ | Holes | $G$ | $G/\log N$ | $G_{10}$ | $R$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Greedy $K=1$ | 10,000 | 19 | 4,561 | 90 | 9.77 | 293 | 6 |
| | 30,000 | 25 | 14,140 | 152 | 14.74 | 603 | 6 |
| | 100,000 | 33 | 47,863 | 224 | 19.46 | 1,208 | 6 |
| Greedy $K=2$ | 10,000 | 32 | 3,232 | 22 | 2.39 | 70 | 12 |
| | 30,000 | 44 | 10,610 | 26 | 2.52 | 141 | 12 |
| | 100,000 | 59 | 39,366 | 63 | 5.47 | 282 | 12 |
| Greedy $K=6$ | 10,000 | 59 | 314 | 3 | 0.33 | 21 | 36 |
| | 30,000 | 82 | 1,462 | 4 | 0.39 | 30 | 36 |
| | 100,000 | 117 | 7,080 | 6 | 0.52 | 34 | 36 |
| Bose–Chowla, $p=23$ | 12,166 | 23 | 5,482 | 75 | 7.97 | 457 | 6 |
| Bose–Chowla, $p=47$ | 103,822 | 47 | 49,463 | 279 | 24.15 | 581 | 6 |
| $p=47$, two translates | 103,822 | 94 | 42,817 | 228 | 19.74 | 530 | 48 |
| $p=11$ seed, then greedy $K=2$ | 100,000 | 59 | 38,869 | 52 | 4.52 | 208 | 12 |
| Dyadic Bose–Chowla union | 10,000 | 62 | 271 | 4 | 0.43 | 12 | 75 |
| | 30,000 | 101 | 255 | 2 | 0.19 | 19 | 90 |
| | 100,000 | 158 | 597 | 2 | 0.17 | 12 | 105 |

The greedy scan starts at 1 and accepts the smallest next legal integer, testing the cap at **all** sums through three times the candidate. On adding $x$ the three updates are $x+$ every old unordered pair with its multiplicity, $2x+$ each old point, and $3x$. The first two updates can overlap and are checked cumulatively. For $K=6$, ordinary gaps below $\log N$ at these cutoffs coexist with balanced gaps above $\log N$. None of these three sample sizes establishes an asymptotic trend.

For Bose–Chowla use the first irreducible $X^3+uX+v$ in lexicographic order, and the first primitive element in coefficient-code order starting at $p$. Compute discrete logs of the $p$ values $X+c$; the code verifies all unordered triple residues are different. Equality of products gives equality of the monic split cubics, since their difference has degree below three and vanishes at $X$. The integer representatives are one plus the canonical residues; the second translate uses 17 modulo $p^3-1$ before this shift. The dyadic union puts one native row at $2^k+\text{residue}$ for the largest prime with $p^3-1\le2^k$. No cross-block cap is imposed. Its shorter gaps come with an observed peak of 105. The seeded greedy extension instead preserves the cap by construction. Full results include $p=11,37$ and the intermediate hybrid sizes. [Script](experiments.py) · [All 23 measurements](results.csv)

From this directory run


## 5. Planting across an infinite sequence of blocks
The direct shift construction in §5.5 gives the shortest proof for bounded or slowly growing triple caps. §§5.2–5.4 address the random planting procedure and the sharper additive cost.

### 5.1. Does the input exist?

Fix $a=1/3-\delta\in(0,1/3)$. Suppose $|[N,2N)\setminus3C|\ll N^a$ on every large dyadic block, $\|r_{C,2}\|_\infty\le K$, and $r_{C,3}(n)\le f(n)=o(\log n)$ with $f\ge1$ nondecreasing. A single fixed $C$ is assumed throughout the positive results. Counting represented targets below $X$, then counting all core triples through $3X$, gives
$$
 X^{1/3}\ll C(X)\ll (X f(3X))^{1/3}.
$$
The lower bound also holds between dyadic scales by monotonicity. No separate global thinness hypothesis is needed for the following arguments.

I found no such infinite core in the sources checked. $N^{1-\eta}$ holes meets the numerical budget when $\eta\ge 2/3+\delta$; an unspecified power saving does not suffice. A density-one assertion alone gives only $o(N)$. The independent sublog-intensity laws of §2, and every deletion from them, actually miss $N^{1-o(1)}$ targets per dyadic block almost surely. The Sidon basis in §3 has zero eventual holes but polynomial triple peaks. A strict $B_3$ with this few holes would already have positive lower cube-root density. None of these observations proves nonexistence under the weaker bounded-pair hypothesis.

### 5.2. Which mixed terms can be controlled for a fixed core?

Assign each hole $h\in[M,2M)$ to its half-open dyadic block. Independently for each $h$ sample $x_h,y_h$ uniformly and independently in $[\lceil M/8\rceil,\lfloor M/4\rfloor]$, and set $z_h=h-x_h-y_h$. Start at a sufficiently large dyadic scale. Write $P$ for all sampled points and $A=C\cup P$. Then $A$ covers eventually, for every realization. Its point count through $t$ coming from plants is $O(t^a)$, by geometric summation. A plant index means one prescribed hole, including all three of its sampled roles. These statements concern the infinite product of these choices.

**Theorem 2 (reduction to one mixed term).** Almost surely all the following hold.

1. Pure planted triples contribute $O(1)$ per target, including triples from different blocks.
2. One planted slot and two core slots contribute $O(F(n))$, with no restriction on the relative scales. Two planted slots from a single index and one core slot also contribute $O(F(n))$.
3. For any fixed $0<\theta<1$, two distinct planted indices and one core slot contribute $O_\theta(F(n))$ at $n$ if the larger planted block scale is at least $n^\theta$.

Thus, for each fixed $\theta$, the only remaining test at the desired rates for this scheme is two different plants from scales below $n^\theta$ against one core element. It includes two indices in the same old block. Controlling this remainder for one fixed $\theta>0$ suffices. In the other direction it counts actual representations up to possible multiplicity of plant labels, so below we also specify the unlabelled version.

*Local core estimate.* For $1\le b\le2$ and an interval $I\subset[0,n]$ of length $O(M)$, $M\le 8n$,
$$
 \#(bC\cap I)\ll M^{b/3}f(30n).
 \tag{1}
$$
Take one $b$-tuple per occupied sum and append $3-b$ arbitrary core entries $\le M$. Their sums occupy $O(M)$ targets below $n+2M$, each with at most $f(30n)$ ordered triples. Divide by $C(M)^{3-b}\gg M^{(3-b)/3}$. Fixed small scales can be absorbed in the constant. Also, for single core points the stronger translation-uniform local argument
$$
 |C\cap I|\ll (M f(3n))^{1/3}                                      \tag{2}
$$
follows by adding three points of $I$ itself. Neither estimate assumes uniform spacing of the core.

*One random index.* With fixed role multiplicities $(i,j,k)$ its contribution equals
$(i-k)x_h+(j-k)y_h+k h$. Unless this is the complete three-role triple, a nonempty pattern of at most three slots has a nonzero coefficient and maximum atom $O(1/M)$. For $b$ core slots and one index, let success mean that the residual target lies in $bC$. The number of core witnesses per success is at most $\max(1,K)$. All realizable values of the index contribution lie in a fixed interval of length $O(M)$. By (1), the expected number of successful indices at scale $M$, for a fixed target and pattern, is
$$
 \ll M^a\min(1,f(30n)M^{b/3-1}).
$$
For either $b=1,2$, sum this over dyadic $M$ by replacing the exponent by $-1/3$ and splitting at $M=f(30n)^3$. The total is $O(f(30n)^{3a})=O((\log n)^{1-3\delta})$. Success indicators are independent across holes. The upper tail at $t=\lceil K_1F(n)\rceil$ is at most $(e\mu/t)^t\le n^{-3}$ for sufficiently large fixed $K_1$, since $\log(t/(e\mu))\ge (3\delta-o(1))\log\log n$. Sum over $n$ and the finitely many patterns. This also proves the auxiliary bound $O(F(n))$ for one plant plus one core point, uniformly in its target (use a bounded positive extension of $F$ at small arguments). Repetitions of a role and dependence between roles from one hole are included.

*Pure plants.* Fix the multiplicities of roles and partition slots into $j\le3$ distinct nonempty index blocks. Exclude the isolated constant pattern $x_h+y_h+z_h=h$, whose contribution is at most six at any target. In every other pattern every block has the atom bound above. In a pure sum at $m$, some block has scale $\asymp m$ and all have scale $O(m)$, since each sampled integer is between $M/8$ and $2M$. There are $O(m^{ja})$ assignments and each success probability is $O(1/m)$, conditioning on all other indices. Thus $\mu\ll m^{ja-1}\ll m^{-3\delta}$. This remains true for every nonempty subpattern obtained by deleting whole index blocks. Lists of $k$ disjoint successful assignments cost at most $\mu^k$ by independence. Choosing fixed $k>2/(3\delta)$ excludes such matchings eventually at all targets almost surely. To bound the total assignments, induct on $j$: fix one index and its position and apply the uniform subpattern count at the realized residual target. A maximal disjoint family of bounded size meets every successful assignment in one of boundedly many indices. Finitely many exceptional target values have finite counts by positivity. This proves the uniform bound, also for pure pairs and single-role labels. In particular the number of plant labels of any actual point is bounded almost surely (apply the single-slot argument).

*Two indices with a polynomially large plant.* For two distinct indices, one role each, group assignments by their largest dyadic scale $M$. There are $O(M^{2a})$ assignments with all smaller indices included. Conditional on the smaller index, the possible large-index contribution has atoms $O(1/M)$. By (1) with $b=1$, summing the probabilities of all eligible assignments is
$$
 \mu_{\rm large}\ll f(30n)\sum_{M\ge n^\theta}M^{2a-2/3}
 \ll f(30n)n^{-2\delta\theta},
$$
where the sum is dyadic. Fixed-size disjoint matchings of sufficiently large size depending on $\theta,\delta$ therefore fail to occur for all large $n$ almost surely, by the same summability test. For one fixed endpoint index, removing it leaves a one-plant-plus-core count at a target $\le n$, already $O(F(n))$. A maximal matching times this degree bound proves part 3. The argument can be imposed simultaneously for all rational $\theta>0$, which gives the assertion for every fixed $\theta$ by inclusion. ∎

For an exact unlabelled decomposition, put $Q=P\setminus C$. Then
$$
 r_{A,3}=r_{C,3}+3\,1_Q*r_{C,2}+3\,r_{Q,2}*1_C+r_{Q,3}.
$$
Every summand is nonnegative. In the residual convolution one can select one canonical label per point of $Q$ and restrict to distinct indices at small scales. The other summands and the complementary part of this convolution have the proved upper bounds. Thus controlling precisely this residual unlabelled count is necessary and sufficient for the stated pointwise bound for the sampled completion, given the matching bound on $f$. This equivalence makes no assertion about every possible global planting method.

### 5.3. A sufficient structural condition under which iteration works

**Theorem 3.** Add to §5.1 the assumption that, for integer $W\ge2$, the family of patterns
$$
 \{(t-C)\cap[0,W]:t\in\mathbb Z\}
$$
has at most $O(W^d)$ distinct members, for some fixed $d$. Then the planting above yields almost surely an asymptotic basis satisfying
$$
                  r_{A,3}(n)\le r_{C,3}(n)+O(F(n)).
$$
In particular this holds if every nonzero difference of core points has bounded multiplicity, as for a strict Sidon core. For a pattern containing two specified offsets $i<j$, the oriented difference $j-i$ fixes at most a bounded number of possible witnessing pairs and hence of translations. Summing over $i,j$ and including singleton and empty patterns gives $O(W^2)$. Bounded *sum* multiplicity alone does not give this pair-difference argument.

*Proof.* Use epochs $[L,L^2)$ for dyadic block scales, with $L=2^{2^s}$. For a fixed target $n$, group assignments by the epoch of the largest planted scale, with all smaller scales admitted. All plant sums tested in that epoch are in $[0,8L^2]$. Success with one remaining core point depends only on its reflected pattern in that window. We may test a deterministic representative of every pattern, including patterns occurring arbitrarily far out. For a representative whose expected number of successful assignments is $\mu$, the probability of a disjoint successful matching of size $k$ is at most $\mu^k/k!$, by ordering its edges and ignoring index coincidences in the upper bound.

Three uniform conclusions follow on an event of probability one. First, the maximum matching is $O(\mu+\log L)$ for **every** pattern: take $k\ge K_2(\mu+\log L)$ with a sufficiently large constant and sum the resulting probabilities over $O(L^{2d})$ patterns and all epochs. Second, on patterns with $\mu\le L^{-\eta}$, for any fixed $\eta>0$, a large fixed $k=k(d,\eta)$ does the same job. Third, for one plant role plus a core point the number of successful indices per epoch is $O(1)$ uniformly in the pattern. In fact, the pair cap implies $|C\cap I|\ll_K \sqrt M$ in every interval of length $O(M)$, since all its pair sums lie in length $O(M)$. Hence the one-index mean is $O(\sum_{L\le M<L^2}M^{a-1/2})=O(L^{a-1/2})$, and distinct successful indices form a matching. All sums over $M$ here are dyadic. The finitely many exceptional epochs have finitely many labels and can be absorbed in a random constant.

For two distinct roles from different indices and an actual target $n$, use (2) on the interval left after conditioning on the smaller index. The expected assignment count in an epoch is
$$
 \mu\ll f(3n)^{1/3}\sum_{L\le M<L^2} M^{2a-2/3}
       \ll f(3n)^{1/3} L^{-2\delta}.
$$
The intervals used here are intersected with $[1,n]$; atoms outside it cannot succeed. If $L\ge(\log n)^{2/\delta}$, this mean is at most $L^{-\delta}$ eventually. The epoch matching then has bounded size. For smaller $L$, the first conclusion gives matching size $O(f(3n)^{1/3}+\log\log n)$. In each matching argument the degree of a fixed index is $O(1+\log\log n)$, by the third conclusion summed over possible residual epochs and the bounded number of roles. Only $O(1+\log\log n)$ epochs can contribute at all. The resulting two-index contribution is
$$
 O\big((1+\log\log n)^2(f(3n)^{1/3}+1+\log\log n)\big)=o(F(n)).
$$
Combine with Theorem 2 to obtain the assertion. ∎

The added hypothesis has content even with bounded triple multiplicity. For example, take disjoint formal atom and centre labels in an integer sequence with unique sums of up to six labels (pad with zero). For each finite cluster of $k$ atoms in an interval of polynomial length in $k$, one may include a different, much larger centre plus every atom of each designated subset. Choose the centres more than twice the cluster width apart, also separating the other epochs from these windows. Using a fresh centre for each subset gives $2^k$ different local patterns up to a common orientation, while equality of two three-sums determines the two multisets of three centre and three atom labels, with at most a constant number of pairings. The sparse integer labels can be chosen by the avoidance argument in §5.4, taking the next cluster sufficiently far beyond all earlier centres and sufficiently large in cardinality. Thus the short-interval hypothesis cannot be inserted merely from a bounded-pair or bounded-triple cap. This observation does not include a near-coverage assertion.

### 5.4. An explicit failure of block-by-block composition

**Proposition.** For every $a>0$ there are a single integer $B_3[1]$ core $C$, sparse prescribed holes at most $O(M^a)$ in each dyadic block, and a planting $P$ covering them with the following properties. Each planting batch increases each pair and triple count against the existing history by $O(1)$. Even the final union has uniformly bounded pair counts. Yet for arbitrarily large $T$ there are $\gg\log T$ triples at $T$ using two old plants of size $T^{o(1)}$ and one future core point. In this example $C$ has many other holes. It refutes iteration of the local estimates as a black-box bound, not the existence of some good planting for a core satisfying §5.1.

*Construction.* Build a master set of distinct positive integer labels with uniqueness of multisets of at most nine labels, identifying shorter sums by padding with zero. Precisely, adjoin zero and maintain the $B_9[1]$ property. With $s$ current labels at most $O((s+1)^{18})$ candidate values spoil the property: cancel appearances of the new value from the two sides; a nonzero coefficient then fixes it from at most 18 old entries. With zero padding, relations with unequal numbers of positive entries are also excluded.

In each epoch take an even $k$ larger than all previous labels and their total number, tending to infinity. Choose a power of two $M\asymp k^D$ with fixed $D>\max(20,1/a)$. Greedily take $k$ new master labels $p_1,\ldots,p_k\in[M,1.1M]$, using this avoidance bound at each step. Choose a further new master label $T\in[2^k,2^{k+1})$ by the same test. Use the $p_i$ as planted points and $3p_i$ as prescribed targets, all in $[2M,4M)$. Include in the much later core block just
$$
                   T-p_{2i-1}-p_{2i},\qquad 1\le i\le k/2.
$$
Repeat with disjoint labels and sufficiently separated epochs. All points are positive. A formal equality of up to three summands on either side in the union can be tested by moving negative atom labels to the other side. This leaves at most nine positive master labels per side, so equality holds exactly when all formal coefficients agree.

In a pure core sum the negative atoms recover its multiset of disjoint pairs and hence its summands. Thus $C$ is strict $B_3$, and $3p_i$ is a genuine hole of $3C$ by comparing centre coefficients. Pure plant sums are unique up to order. A union pair with one core point and one plant still has at least one uncancelled negative atom identifying that core point. The number of centre labels distinguishes this case from the two pure types. The final ordered pair cap is at most two. At the time of adding a whole plant batch, each new triple using that batch has a positive coefficient at a new atom, which is absent from the previous history. A target fixes its formal signature, with at most three possible such atoms. Removing the indicated plant leaves a pair with bounded multiplicity, proving the claimed $O(1)$ increment, including all permutations. New pairs obey the final cap. In contrast, at $T$ every one of the $k/2$ disjoint pairs, together with its future core point, gives six ordered witnesses. Here $k\asymp\log T$ and $p_i\le 1.1M=T^{o(1)}$. The history can even be inspected a fixed polynomial distance beyond the planting scale without seeing this core block. The final core has $O(\log X)$ elements through $X$ if the epochs grow as above, so the example cannot be mistaken for the hypothetical near-basis. ∎

**Status.** The sparse-hole input and the far-core estimate are logically separate. Theorems 2 and 3 remove the latter issue for a structured class, including strict Sidon cores, conditional on the former. For an arbitrary bounded-pair core with the stated number of holes, neither a counterexample to the existential conditional theorem nor a proof of it follows from the obstruction. The deterministic construction below covers a further range of caps without the pattern hypothesis.

### 5.5. A direct deterministic iteration for smaller triple caps

There is a second way to iterate that needs no hypothesis on differences or local patterns. It gives a quantitative tradeoff and, in particular, settles the conditional planting question for **every bounded-triple core** satisfying the hole estimate.

**Theorem 4.** Suppose $H(X)=|[1,X]\setminus3C|=O(X^a)$ with $0<a<1$ and $r_{C,3}\le f$ for a nondecreasing $f\ge1$. There is a superset $A$ covering all sufficiently large integers such that only one new point per hole is needed and
$$
 r_{A,3}(n)\ll (1+\log\log n)^2 f(n).
$$
Consequently $f(n)=o(\log n/(\log\log n)^2)$ suffices for sublogarithmic completion and $f(n)=O(\log n/(\log\log n)^3)$ suffices for the $O(F(n))$ conclusion. A bounded triple cap gives $O((\log\log n)^2)$. The dyadic hole hypothesis in §5.1 implies this cumulative one by geometric summation.

*Proof.* Choose a fixed $1<b<1/a$. Split the tail of the positive integers into epochs $[L_j,L_{j+1})$ where $L_{j+1}=\lceil L_j^b\rceil$, starting sufficiently far out. In one epoch sample $r$ independent integer shifts uniformly in $[L_j/8,L_j/4]$. For each original hole $h$ in that epoch, the probability a shift $t$ has $h-t\notin3C$ is at most $O(H(L_{j+1})/L_j)=O(L_j^{ab-1})$, since the differences are positive and distinct as $t$ varies. The expected number of holes for which all shifts fail is $O_r(L_j^{ab-r(1-ab)})<1$ when $r>ab/(1-ab)$ and $L_j$ is sufficiently large. Fix a list with no failures. For $a<1/2$, one shift per epoch works by choosing $b<1/(2a)$; equivalently there are at most $H(L_{j+1})^2=o(L_j)$ bad differences of holes. For each hole take a successful $t$, write $h-t=c_1+c_2+c_3$ with $c_1$ largest, and adjoin only $p=c_1+t$. Then $h=p+c_2+c_3$ and $h/3\le p\le h$. In particular the number of added points in a dyadic block at scale $M$ is $O(M^a)$. No future addition can destroy coverage.

Label the points of $C$ by zero and all others by one shift that produced them. An epoch-$j$ point is in $[L_j/3,L_{j+1}]$. In a triple at $n$ designate a largest slot, whose value lies in $[n/3,n]$. Its label is zero or comes from one of $O(1)$ epochs: for such epochs $L_j\le3n$ and $L_{j+1}\ge n/3$, and consecutive epoch boundaries eventually grow by a factor greater than 10. The other two slots have $O(1+\log\log n)$ possible labels each, since $L_j\le3n$. With the slots and their labels fixed, subtract the three shifts to recover a core triple at one target $\le n$. This is injective for fixed labels; sum the bounds. All configurations of two old plants and a far core element are included. ∎

This construction replaces the random three-point witness by a single translated core point in each repair. It also explains why merely summing the constant from the one-dyadic-block lemma loses information. Theorem 4 handles every fixed power saving in the hole count when its multiplicity budget permits it. The constants, including the number of shifts per epoch, may depend on the exponent. For $f=O(F)$ in full generality its loss of two factors of $\log\log n$ matters; Theorem 3 has the stronger conclusion under its pattern assumption.


## 6. Supplementary finite tests
The projective Singer rows use the line spanned by $1,X$ in the projectivization of $\mathbb F_{p^d}$, with a generator of the cyclic quotient by scalars. A product of $d-1$ line elements is represented by a polynomial of degree at most $d-1$; normalize leading coefficients and regard the scalar point as a missing linear factor. Proportional products agree only for the same multiset. The code checks all unordered $(d-1)$-sum residues. The moment curve uses the ordinary integer lift $1+t+p[t^2]_p+p^2[t^3]_p$. These are single rows.

| Row | $N$ | Ordinary gap | Balanced gap | Ordered peak |
|---|---:|---:|---:|---:|
| Singer, $p=97,d=3$, pair-unique | 9,507 | 1 | 4 | 93 |
| Singer, $p=23,d=4$, triple-unique | 12,720 | 95 | 471 | 6 |
| Singer, $p=47,d=4$, triple-unique | 106,080 | 109 | 281 | 6 |
| Moment curve, $p=23$ | 12,167 | 144 | 366 | 9 |
| Moment curve, $p=47$ | 103,823 | 190 | 354 | 12 |

For adaptive pruning, start with independent membership probabilities $\min(0.99,c\,x^{-2/3}(\log(2x))^{\alpha/3})$, $c=(6/\Gamma(1/3)^3)^{1/3}$. The leading mean of the unordered distinct-triple count is $(\log n)^\alpha$ by the simplex integral. Process retained integers in increasing order, accepting one exactly when the $B_3[K]$ cap survives globally. Each table entry is the componentwise median over eight NumPy seeds, 1 through 8, at $N=100{,}000$. This tests a specific adaptive pruning, without any asymptotic extrapolation.

| $\alpha$ | Cap | Size | Holes | Ordinary gap | Balanced gap | Ordered peak |
|---|---|---:|---:|---:|---:|---:|
| 0 | Parent | 93 | 20,944 | 12.5 | 58 | 43.5 |
| 0 | 1 | 24 | 49,217 | 837 | 2,545 | 6 |
| 0 | 2 | 44.5 | 45,302.5 | 154.5 | 531 | 12 |
| 0 | 6 | 87.5 | 22,332 | 14.5 | 82 | 36 |
| 0.5 | Parent | 137 | 2,755 | 3 | 19.5 | 81 |
| 0.5 | 1 | 25.5 | 49,070 | 726.5 | 2,847 | 6 |
| 0.5 | 2 | 47 | 44,520.5 | 103.5 | 463 | 12 |
| 0.5 | 6 | 96.5 | 17,305 | 10.5 | 58 | 36 |

The finer distinction is visible at $\alpha=1/2$: the unpruned and $K=6$ medians have ordinary gaps below $\log(100{,}000)$, yet their balanced gaps are already larger and their peaks are substantial. [Supplementary script](supplementary.py) · [All 69 measurements](supplementary.csv)



Both CSV files reproduced byte-for-byte on a second run. An independent brute-force greedy scan through 219 agreed for all three caps; direct ordered enumeration and a separate backward search also agreed on the four reported gap and count statistics there.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 supplementary.py
```
