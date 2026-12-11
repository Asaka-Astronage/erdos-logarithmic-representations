# Multiple tilings and the exponential-moment lift

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note.

**PASS for the conditional lift.** Its pointwise integer conclusion is $r_3(n)=o(\log n)$. The moment hypothesis is on a uniform finite-field target. The proof does not establish the stronger pointwise rate $O(\log n/\log\log n)$ or the project's integer moment.

**Exact colored tilings force a rich plane.** Fix an upper bound on the size coefficients. For all sufficiently large primes, an exact three-factor tiling with each size comparable to $p$ has a factor with at least $c p$ points in one affine plane, for a constant $c>0$ independent of $p$. The union has an ordered self-triple peak $\gg p$. This rules out the proposed exact companion rows even if one drops the pair hypothesis. The proof in §§2–4 uses a polynomial interpolation argument and parallel chords. Parseval alone falls short. Exact tilings with all three factors affinely spanning three-space do exist.

**The unrestricted bounded-moment case remains unresolved.** At every requested prime we found a $3p$-point self-cover. At the counting threshold there is a moment obstruction, and bounded-multiplicity rows can miss an arbitrarily small *fixed* fraction at a suitable fixed size coefficient. Neither result settles power-saving holes or full coverage with uniform exponential moments at general fixed density. No unconditional integer basis follows.

All tuples are ordered and allow repetition. Write $H=\mathbb F_p^3$, $N=p^3$, $P(E)=\max_\pi|E\cap\pi|$ over affine planes, and $R_j(E)=1_E^{*j}$ with counting convolution. A colored triple has one designated slot from each factor. Set union always discards duplicate points.

## 1. Audit of the conditional lift
The hypotheses are a sequence $1<q\le p_{k+1}/p_k\le Q<\infty$, fixed depth $d=61$, same-level common shapes with fresh independent uniform translations at distinct parents, full coverage at each level, and a common pair cap $S_0$. The root needs $T_1=\|R_3\|_\infty=o(\log p)$. Rows 2 through 61 need maximum plane cap $P_p=o(\log p)$ and $\mathbb E_Y e^{t R_3(Y)}\le K(t)<\infty$ uniformly for **each** fixed $t>0$. All asymptotics here are along the prime sequence. [earlier, Theorem B](../w5_beyond_proof_h/README.md) · [study 4, §§2–4](../w4_weak_lift_audit/README.md)

**Pure counts and conditioning.** For each prescribed vector prefix, the ordered pair count is at most $S_0^i$ at depth $i$, by extending one row at a time. For a fixed full target let $X_i$ be its ordered triple prefix count. $X_1\le T_1$. Conditional on the history to $i-1$, join two ordered witnesses when they use a common parent in any slot. Fixing that parent in any given slot leaves a prescribed prefix pair sum. Thus $\chi=1+9\lceil S_0^d\rceil$ colors suffice, including all permutations and diagonal witnesses. A deterministic greedy coloring of the previously revealed graph is measurable. One witness extends in exactly $R_3(Y)$ ways. Its shift sum has a nonzero coefficient among 1, 2 and 3 for $p>3$, so $Y$ is uniform. Coincident parents reuse their shift and each slot independently chooses its child. Disjoint-parent witnesses depend on disjoint fresh shifts. Adding a finite initial prime restriction has no effect on the lift.

Hölder across colors and independence inside each color give
$$
 \mathbb E[e^{tX_i}\mid\mathcal F_{i-1}]
 \le \prod_{h=1}^\chi K(\chi t)^{|C_h|/\chi}
 = e^{g(t)X_{i-1}},\qquad g(t)=\log K(\chi t)/\chi .
$$
Enlarge $K(t)$ to at least $e^t$. There are only 60 iterations, so $g^{\circ60}(t)$ is a finite constant for fixed $t$. For fixed $\varepsilon>0$, a union over $p^{183}$ targets has failure probability at most $p^{183-t\varepsilon}\exp(g^{\circ60}(t)T_1)$, tending to zero for $t\varepsilon>185$. Diagonalizing over $\varepsilon=1/j$ gives a deterministic threshold $o(\log p)$ with high probability. One must do this before conditioning on success of mixed tests. Every legal triple extends at any prescribed next target by full coverage of the common row shape. An invertible linear change on the completed vector space permutes targets.

**Repeated rows and size.** A single largest atom contributes at least $p^{-3}e^{tT}$, whence $\limsup T/\log p\le3/t$ for every $t$. Also $ (|\Gamma|/p)^3=\mathbb E R_3\le\log K(t)/t$ by Jensen. A companion family on the requisite sequence can therefore be repeated at every level. For possibly different root rows, $a=\max(1,\max_{p_k\le p}|\Gamma_{k,1}|/p_k)$ satisfies $a^3=o(\log p)$ by the mean bound by $T_1$ and splitting off a fixed initial segment. One factor $a$ enters the stage cardinality. The companion factors have bounded size coefficients.

**The two mixed convolutions.** Encode the entire sum of the old slots as one residue. For $b=1,2$ new slots there are at most $O(a^{3-b}p^{(3-b)d})$ distinct old residues, since each earlier stage has $O(a p_k^d)$ elements and the scales grow geometrically. Until the end of the vector calculation each residue has weight one. Let $G$ be uniform in $GL_{3d}(p)$, independent of the tree. The following are the checks needed to transfer the study 4 estimates to unequal rows.

1. At a depth $m$ invocation pad the fixed support to $w=\max(|D|,\lceil p^{(3-b)m-1/4}\rceil)$ for estimating means. Projection to the first $i$ rows after a uniform automorphism has maximum fibre $O(wp^{-3i})$ through $i=6$ with high probability. Indeed the expected sum of squared deviations is at most $w$, and $p\sqrt w\le wp^{-18}$ since $m\ge51$. At later $i$ the bound is $O(wp^{-5i/2}+p^7)$. A fibre larger than the floor supplies ordered affinely independent 7-tuples in number comparable to its seventh power. Six independent differences are killed with probability at most $p^{-18i}$. The resulting failure exponent at the main threshold is $-i/2$. Padding is used only for upper bounds, never to assert injectivity.
2. For $j=1,2$, the number $X_i^j$ of compatible full labels with $j$ prefixes is $O_d(a^j(wp^{-(3-j)i}+p^{7+j}))$. Initially multiply the projection maximum by the product of prefix sizes to the power $j$, charging the root once per slot. After the cutoff the conditional one-step mean factor is $O(p^{-(3-j)})$ and the child cap is $1$ or $S_0$. Sharing a parent gives degree at most $j^2\max X_{i-1}^{j-1}$, with $X^0$ the projection fibre bound. For $i\ge7$ the ratios of main terms in threshold versus color count are at least $p^{i/2-5/2}$ for one slot and $p^{i-2}$ for two. The successive floors have ratio $p$. The bounded-variable exponential estimate therefore gives failure $\exp(-\Omega_d(p))$ after increasing the fixed induction constant. The factors $a^j/a^{j-1}\ge1$ suffice. No additional root coefficient is charged after the cutoff.
3. Cut $s_1=5$ rows from the end for one new word and $s_2=10$ for two. The padded floor disappears since $2s_1>8+1/4$ and $s_2>9+1/4$. Multiplying each compatible prefix by the expected suffix count gives total conditional mean $O_d(a^b w/p^{(3-b)m})$. At the critical full depth it is $O(a^3)=o(\log p)$. In the one-new small-support test $w=p^{2m-1/4}+O(1)$ when the original size is below the cutoff. If the unpadded support projects injectively, each parent has at most one label and at most one completed word. Different parents have independent suffixes, and the mean is $p^{-1/4+o(1)}$. A sufficiently large constant threshold works simultaneously over all targets.
4. For two old slots, project to depth 56. Expected colliding pairs are $p^{76+o(1)}$, whence the number of nonsingleton values is at most $p^{76+1/4}$ with high probability. Four affinely independent labels in one fibre have expected count $p^{8(61)-9(56)+o(1)}=p^{-16+o(1)}$. In the recursive one-new test on the bad values, $2(76+1/4)-3(51)=-1/2$. Hence only $O(1)$ bad parents can contribute at any target. For one old slot the depth-51 projection and the further five-row cut have collision exponents $2(61)-3(51)=-31$ and $2(61)-3(46)=-16$. The two recursive support sizes meet the padding cutoffs at depths 56 and 51. For the standalone mixed pair at depth 61 the exponent is $122-168=-46$. To use the recursive tests, sample the surjection in law as $LJ$ with $L$ a fresh independent automorphism of its image, condition on $J$, and test the then-fixed projected support using $L$ and the prefix tree. The other events are intersected by adding failure probabilities. Conditioning the final table on a previously passed dependent test would not justify independence.
5. In the two-old case, singleton parents contribute independent variables of cap one. A bad suffix fibre lies in an affine space of dimension at most two by the four-label estimate. Successive projection ranks sum to at most two. Ranks zero force a single possible child, and a single positive rank costs at most $P_p$. For ranks $1,1$ the first branching has at most $P_p$ children. At the next row each separate child's subtree must hit a fixed projected affine set of size at most $p$, with probability at most $p|\Gamma_i|/p^3=O(p^{-1})$. This necessary test also works with intervening zero ranks. Given the first branching, fresh shifts are independent there. The probability $k$ or more survive is $p^{-k+o(1)}$ for fixed $k$. Choose $k>6d+2$ to cover all prefix/target tests. Each survivor costs at most $P_p$ completions. All these rows are in the suffix. Thus exceptions cost $O(P_p)$, with no root plane hypothesis.
6. With one old and two new, injectivity fixes the old label for each terminal parent pair. The recursive small-support test bounds the number of groups sharing a specified parent by $O(1)$ upon subtracting that parent from the prefix target. Each group has cap at most $S_0^d$ by the deterministic pair bound, and disjoint groups have independent subtrees. For variables of cap $B$ in $h$ independent-within-color classes, their sum exceeds $z>\mu$ with probability at most $(e\mu/z)^{z/(Bh)}$ by Hölder and the exponential chord bound. With fixed $B,h$, $\mu=o(\log p)$, and $z=\varepsilon\log p$, this is $p^{-\omega(1)}$ for each fixed $\varepsilon>0$. This controls both the colored two-new groups and the one-new singleton groups. The same estimate with polynomially small mean gives the constant threshold in item 3. Combining events and diagonalizing gives the two unweighted mixed bounds $o(\log p)+O(P_p)$ and $o(\log p)$, and $O(1)$ for mixed pairs.

**Carries, weights, and infinitely many stages.** Put $D=3d$, $M=p^D$, $E(x)=\sum_{i=0}^{D-1}[x_i]_p p^i$, and $U=G^{-1}W$ for the legal leaves $W$. Reduce $E(U)+\mathcal D$ modulo $M$, then add $M+hM$, $0\le h\le L$, where
$$
 \mathcal D=\{-\sum_{i=1}^{D-1}e_i p^i:0\le e_i\le2\}.
$$
For a vector witness the raw digit excess is $h_i p^{i+1}$ at each position, $0\le h_i\le2$. One summand absorbs the negative of all lower excesses. This includes row boundaries, and the top excess vanishes modulo $M$. Reduced labels sum to $E(v)+jM, 0\le j\le2$. The heights realize every $5M\le n<(3L+4)M$ by distributing $\lfloor n/M\rfloor-3-j\in[0,3L]$. Take $L\ge2$ with $5Q^{3d}\le3L+4$. At $5M+E(v)$ choose heights $(2-j,0,0)$ and correct only the first slot. The second and third integers recover their uncorrected vector words, which determine the first from $v$. Thus this carry correction even injects all ordered vector witnesses into one integer fibre.

Conversely fix corrections, ordered positions, and heights. Subtract the corrections modulo $M$ and include the entire old sum $z$ as **one** word $E^{-1}([z]_M)$. With $b'$ words the incoming carries satisfy $c_0=0, 0\le c_i\le b'-1$. The field target digit is the corrected residue digit minus $c_i\bmod p$. Only then apply $G$. Boundedly many patterns overcount every representation, and a fixed old residue lifts to $O_L(1)$ whole integer sums. For two old slots restore their ordered pair weight. Old pair weights are uniformly bounded because a pair with largest stage $k$ satisfies $M_k\le n<2(L+2)M_k$, which allows boundedly many stages. At each one the pure and mixed pair estimates are constant. Assign overlapping points one stage of membership. For triples replace 2 by 3. This induction on the number of slots avoids repeated multiplication by a past-stage constant. Stage coverage intervals meet, $\log n=3d\log p+O_L(1)$ on eligible scales, and a good table exists for each fixed past with uniform failure estimates. Sequential selection proves the claimed asymptotic basis theorem.

**Power-saving holes.** If the hole density is $\delta\le C p^{-\eta}$, choose $s>3/\eta$ independent uniform translates and keep the original set as well. Shifting one slot shows that the expected number remaining is at most $p^3\delta^s=o(1)$. Fix successful labels. For $u=s+1$ labels, the repaired triple count is bounded pointwise by a sum of $u^3$ translates of the original count. Hölder on uniform $Y$ gives $\mathbb E e^{tR'_3(Y)}\le K(u^3t)$ with no independence assumption on the translated counts. The other bounds are $u|\Gamma|,uP,u^2 S,u^3T$. This works level by level, including at a root with just the peak condition. A fixed positive hole fraction does not make $p^3\delta^s$ small for fixed $s$. The replay covered 175,616 ordered witnesses across two different radices and separately checked the conditional moment inequality on all 125 shift assignments of its example. Replay output


## 2. What the Fourier identity says
Use $\widehat f(\xi)=\sum_x f(x)e^{-2\pi i \xi\cdot x/p}$. Fourier inversion gives the equivalence
$$
 1_A*1_B*1_C\equiv M
 \quad\Longleftrightarrow\quad |A||B||C|=Mp^3
 \ \text{and}\ Z(A)\cup Z(B)\cup Z(C)=\mathbb P^2(\mathbb F_p).
$$
Here $Z$ consists of projective **normals** of balanced families of parallel planes. Indeed, if $n_\xi(c)=|\{x\in A:\xi\cdot x=c\}|$, the polynomial $\sum_c n_\xi(c)X^{[c]_p}$ vanishes at a primitive $p$-th root precisely when it is a multiple of $\Phi_p=1+\cdots+X^{p-1}$. All its coefficients must be equal. This also proves scalar invariance of $Z$. If all sizes are comparable to $p$ and $M$ is a positive bounded integer, each size is $<p^2$ for large $p$. Their product is divisible by $p^3$, so **each size is** $m_i p$, with $m_i$ positive bounded integers and $m_A m_B m_C=M$. For a self-tiling $\widehat{1_\Gamma}(\xi)^3=0$ for every nonzero $\xi$, hence $1_\Gamma$ is constant. The only indicator solutions are the empty set and all of $H$.

For $|A|=mp$ let $v=p^2+p+1$, $K=v-|Z(A)|$, $P=P(A)$. Unnormalized Parseval in dimensions three and one gives, exactly,
$$
  mp^4-m^2p^2
  =p\sum_{[\xi]}\sum_c(n_\xi(c)-m)^2.
$$
For an unbalanced direction the inner sum is at most $(P-m)mp$, since $\sum_c n_\xi(c)^2\le Pmp$. Thus $K(P-m)\ge p^2-m$, which also proves the proposed weaker inequality $KP\ge p^2-m$. Taking $|Z|\ge v/3$ gives only a constant improvement on the trivial $P\ge m$. Nothing in this calculation yields a linear plane intersection.

**Scope of the factorization literature.** Rédei's normalized prime-cardinality theorem gives a subgroup factor in a unique factorization. Translate each factor separately to contain zero. At sizes $p,p,p$ this gives an entire affine **line** before normalization. Fourier vanishing itself extends to every level of tiling. The coprime-multiplicity Hajós theorem for cyclic subsets assumes factors that are initial arithmetic progressions in cyclic subgroups. Arbitrary $mp$-point sets in three-space need not be cyclic subsets. Likewise a theorem on factorizations of a cyclic ambient group does not give this vector-space assertion. The two-factor strong-cylinder result has a different hypothesis of uniqueness. [Rédei, 1965, original volume](https://real-j.mtak.hu/7412/) · [Corrádi–Szabó, Theorem 1](https://msp.org/pjm/1989/140-1/pjm-v140-n1-p04-p.pdf) · [Szabó, Hajós' theorem for multiple factorizations](https://www.academia.edu/18570145/Haj%C3%B3s_theorem_for_multiple_factorizations) · [Szabó–Sands, factorization monograph](https://link.springer.com/book/10.1007/978-93-86279-22-4) · [Kolountzakis–Matolcsi, level tiling and Fourier transforms](https://real.mtak.hu/7947/1/Tiles%20with%20no%20spectra.pdf) · [Strong cylinder and the two-factor problem](https://arxiv.org/abs/2611.11414)

For $m=1$ Ball–Gács–Sziklai also bound the number of permutation projections of a nonplanar $p$-point graph, with leading upper bound $2p^2/9$ in their two-parameter chart. A balanced direction gives graph coordinates, and at most $O(p)$ normals lie outside a chart. For $m>1$, any one balanced projection can be split into $m$ graphs, but other balanced projections need not preserve that splitting. The proof below works with the original set. [Ball–Gács–Sziklai, main theorem and example](https://web.mat.upc.edu/simeon.michael.ball/thegacsway.pdf)


## 3. Many balanced normals force a rich plane
**Proposition.** Given $\alpha>0$ and a positive integer $m$, there exist $c(\alpha,m)>0$ and $p_0(\alpha,m)$ with the following property. If $p\ge p_0$, $|A|=mp$ and at least $\alpha v$ normals are balanced for $A$, then $P(A)\ge c(\alpha,m)p$. No assumption on pair or triple counts, parametrizations or algebraic degrees of $A$ is needed.

### 3.1. Low-degree moments and separation

Take $0<\alpha\le1$ and $k=\lfloor\alpha p/4\rfloor$. For $1\le j\le k<p-1$ the homogeneous polynomial
$$
 F_j(u)=\sum_{x\in A}(u\cdot x)^j
$$
vanishes on every balanced normal modulo $p$, since $m\sum_{t\in\mathbb F_p}t^j=0$. A nonzero homogeneous polynomial of degree $j$ has at most $jp+p+1$ projective zeros here. On an affine chart this is the elementary bivariate root bound $jp$, with at most $p+1$ points at infinity. For large $p$ this is less than $\alpha v$. Thus $F_j$ is the zero polynomial. All multinomial coefficients are invertible for $j<p$, and the constant moment is $mp=0$ in characteristic $p$. Consequently
$$
  \sum_{x\in A} f(x)=0 \qquad(\deg f\le k)
$$
also over the algebraic closure $K=\overline{\mathbb F_p}$. In particular **no polynomial of degree at most $k$ separates a single point of $A$** from all the others. Every injective linear projection of $A$ onto a subset of $K^2$ inherits this property by pullback. The next argument uses projection centers over $K$ only for interpolation. The final incidence counts are all over $\mathbb F_p$.

### 3.2. A plane interpolation lemma

Let $S\subset K^2$, $|S|=n$, have the preceding no-separator property, with $n=O(k)$ and $k\to\infty$. Then $S$ is covered by plane curves of **bounded total degree**, depending only on an upper bound for $n/k$. We give the argument in arbitrary characteristic.

Choose a nonzero polynomial vanishing on $S$ of degree $r=O(\sqrt n)$ by counting coefficients, and take its square-free part. Homogenize to a projective curve $f$. Write $e=\lfloor k/2\rfloor$. For each irreducible factor $h$ of degree $t\le r$, degree-$e$ plane forms restricted to $h$ have dimension
$$
 \binom{e+2}{2}-\binom{e-t+2}{2}=t(2e-t+3)/2 .
$$
For all large $k$, $r=o(k)$ and $e\ge r$. Choose a fixed $D_0>8\sup(n/k)+8$. The displayed dimension exceeds $n$ for $t>D_0$. The forms vanishing on $S$ have codimension at most $n$, hence they cannot *all* be divisible by any such $h$. Over the infinite field $K$ pick one degree-$e$ form $g$ vanishing on $S$ that is divisible by none of these finitely many large factors.

Write $f=f_{\rm lo}f_{\rm hi}$ at this cutoff. Every point of $S$ off $f_{\rm lo}$ belongs to the finite complete intersection $V(f_{\rm hi},g)$. At a point of its reduced support there is a form of degree at most $\deg(f_{\rm hi})+e-2$ separating that point from the other support points. For completeness, for coprime forms of degrees $h,e$, twist the Koszul resolution of their ideal by $h+e-2$. On $\mathbb P^2$ one has $H^1(\mathcal O(j))=0$ and $H^2(\mathcal O(-2))=0$, so forms surject onto sections on the finite intersection scheme. Its local Artinian factors permit prescribing a nonzero value at one point and zero at the rest. This argument allows tangencies and points at infinity. Multiplying the separator by $f_{\rm lo}$ gives a separator on $S$ of degree at most $r+e-2\le k$, a contradiction. If $f_{\rm hi}=1$ there is nothing to remove.

Trim the low factors to a minimal subcover. Each retained component has private points lying on no other retained component. If it has $b$ private points, separate one using the product of the other components times $b-1$ lines, each through one other private point and avoiding the selected point. This costs at most $r+b-1$ degrees. Hence $b\ge k-r+2$, and the number of components is at most $n/(k-r+2)$. Their individual degrees are at most $D_0$, proving the lemma. Only a coarse bounded degree is asserted.

### 3.3. Two projections and the parallel-chord estimate

Choose two nonparallel kernel directions over $K$, each avoiding the finitely many chords of $A$, and project to two planes. Pull back a covering polynomial from §3.2 for each image. This puts $A$ on two cylinder surfaces of bounded degree $B=B(\alpha,m)$. Each irreducible component of a cylinder is invariant under all translations along its kernel direction, since it is itself the pullback of a plane curve. A common irreducible surface component is invariant under both directions. It contains the plane through any of its points parallel to their span, hence **is** a plane. Off the common planes, Bézout puts $A$ on a union of space curves of bounded total degree, by removing the common surface factors and intersecting the residual surfaces. Any planar curve component can be assigned to a plane containing it. Even a plane over $K$ contains at most $P(A)$ rational points of $A$: four affinely independent rational points remain independent over $K$, so its rational points lie in some rational affine plane. We conclude that after discarding at most $H_0P(A)+O_B(1)$ points for a constant $H_0=O_B(1)$, all remaining points $A'$ lie on a union of genuinely nonplanar irreducible curves of bounded total degree. The harmless constant allows residual isolated points. Write $n'=|A'|$.

Here is the chord estimate needed for **arbitrary subsets** of these curves. Of the ordered pairs of distinct points of $A'$, one may discard $O_B(p)$ such that each projective chord direction occurs $O_B(1)$ times among the remaining pairs. This step counts directions of differences, whereas $Z(A)$ counts normals. Projective point–line incidence will relate them.

To verify it, assign points to components to avoid double counting. For each ordered pair of nonplanar irreducible curves $C,D$ of bounded degree (possibly equal), take polynomial tangent vectors $v_C(x),v_D(y)$ of bounded degree, nonzero and spanning the tangent on a dense smooth open. An explicit justification is to project $C$ along two general directions to plane curves, each of degree at most $\deg C$. The pulled-back defining equations vanish on $C$. Each nonconstant projection of curves has degree at most $\deg C<p$, hence is generically separable. At general smooth points the tangent planes of the two cylinders are spanned by the tangent line and the respective projection directions. Choose the directions so these planes differ generically (equivalently choose them independently of a general tangent). The cross product of their gradients supplies $v_C$, and likewise for $D$. All bounds are uniform in the curves for $p$ sufficiently large in terms of $B$.

On $C\times D$ consider
$$
 \Delta(x,y)=\det(x-y,v_C(x),v_D(y)).
$$
It does not vanish identically. Otherwise fix a general smooth $x$ with $v_C(x)\ne0$. Projection of $D$ to the pencil of planes through the tangent line $\ell=x+K v_C(x)$ has zero differential at general $y$: the tangent to $D$ lies in the plane spanned by $\ell$ and $y$. This projection is a ratio of two affine linear forms vanishing on $\ell$. If nonconstant, its degree on the normalization is at most $\deg D$ by plane sections. A function of zero differential over the algebraically closed field of characteristic $p$ is a $p$-th power, so a nonconstant such function has degree at least $p$. Constancy would put $D$ in a plane through $\ell$. Both possibilities contradict the hypotheses. The argument covers $C=D$ and needs no rational parametrization.

The exceptional locus $\Delta=0$ on the irreducible surface $C\times D\subset\mathbb A^6$ has dimension at most one and bounded degree by Bézout. The product has bounded degree, for example by the Segre degree bound for the projective product followed by linear projection to the affine product coordinates. A bounded-degree curve in any affine space over $K$ has $O_B(p)$ rational points: on each component slice a nonconstant coordinate at the $p$ rational values and use Bézout. This proves the discarded-pair bound, including vanishing tangents and the diagonal. For a fixed direction $u$, the two independent linear equations $x-y\parallel u$ cut the product surface. At a pair with $\Delta\ne0$ these equations have rank two on the tangent space, hence the pair is isolated in the slice. Indeed a nonzero cross product of the two defining gradients forces the curve's Zariski tangent space to have dimension at most one, so both points are smooth at every pair retained. The isolated intersection points are bounded by the degree of the product by the isolated-point form of Bézout, even if the slice has a curve component elsewhere. This proves the stated chord estimate. The use of isolated secants for a polynomial parametrization has a precursor in the study 2 calculation. [study 2, Proposition 1](../w2_curves_nogo/README.md)

### 3.4. Counting the parallel chords in a plane direction

Put the good ordered chord counts $w(u)$ on the $v$ points of the rational projective plane at infinity. We have
$$
 0\le w(u)\le C_B,\qquad W=\sum_u w(u)=n'(n'-1)-O_B(p).
$$
For a projective line $L$ let $b_L=\sum_{u\in L}w(u)$. Its mean is $\bar b=(p+1)W/v$. The point–line incidence matrix $J$ satisfies $J^\mathsf TJ=pI+\mathbf1\mathbf1^\mathsf T$ since two distinct points have one common line and a point lies on $p+1$ lines. Consequently
$$
  \sum_L(b_L-\bar b)^2=p\sum_u(w(u)-W/v)^2=O_B(p^3).
$$
Each balanced normal gives one line $L=\mathbb P(\ker\xi)$. The number of ordered **distinct** pairs of all of $A$ on the same projection level is exactly $p m(m-1)$ for this normal. All good pairs counted by $b_L$ occur among them. Since at least $\alpha v$ lines obey $b_L\le p m(m-1)$, the variance identity forces
$$
 \bar b\le p m(m-1)+O_{\alpha,B}(\sqrt p),\qquad
 (n'/p)^2\le m(m-1)+O_{\alpha,B}(p^{-1/2}).
$$
But $n'\ge mp-H_0P(A)-O_B(1)$. The gap $m-\sqrt{m(m-1)}>0$ proves the proposition, including $m=1$. For example one may take any $c$ strictly below $(m-\sqrt{m(m-1)})/(2\max(1,H_0))$ for sufficiently large $p$. For $\alpha=1/3$ a coarse explicit coefficient is available. Eventually $k\ge p/13$ and $r\le k/2$. Take $D_0=104m+9$ in §3.2. There are at most $26m$ retained plane-curve components in each projection, so one can use $B=26m(104m+9)$ and $H_0\le B+B^2$ by Bézout. Since $m-\sqrt{m(m-1)}>1/2$, $P(A)\ge p/[4(1+B+B^2)]$ for all sufficiently large $p$ depending on $m$. This coefficient is deliberately coarse and the argument supplies no test at the experimental primes.


## 4. Consequences for exact multiple tilings
At least one of three factors has $|Z|\ge v/3$. Apply §3 with $\alpha=1/3$, taking the minimum of the constants for the finitely many allowed $m_i$. This answers the linear plane-intersection question affirmatively. If $h\gg p$ points of $\Gamma=A\cup B\cup C$ lie on a plane $x+V$, their $h^3$ ordered triples all sum into $3x+V$, of size $p^2$. Thus $\|R_3(\Gamma)\|_\infty\ge h^3/p^2\gg p$. For each fixed $t>0$, $\log\mathbb E e^{tR_3}\ge t\|R_3\|_\infty-3\log p\to\infty$. This disposes of the simultaneous plane, pair and triple tests and of the weaker all-parameter moment version for exact colored tilings.

**Explicit full-affine-span example.** For $p$ odd, $2\le m\le p$, take $A$ to be the union of the lines
$$
 \{(t,(j\bmod2)t,j):t\in\mathbb F_p\},\qquad j=0,\ldots,m-1 .
$$
Let $B,C$ be its successive cyclic coordinate permutations. Each factor has size $mp$. Its first two lines are skew, so each factor spans three-space. Fixing one layer per slot gives three directions $(1,a,0),(0,1,b),(c,0,1)$, with $a,b,c\in\{0,1\}$. Their determinant is $1+abc\ne0$. Every target therefore has exactly one ordered colored representation for those layer choices and $m^3$ overall. This construction contains entire lines, so already its self-triple maximum is at least $p^2$ and its pair maximum at least $p$. The distinction between affine span and the size of the *largest* plane intersection is essential here.


## 5. Almost-tilings and unrestricted self-covers
There are two inequivalent relaxations. A colored count can agree with its mean $M$ off a small set, or it can merely be positive off a small set. In the first case, under uniform integrability of the squared counts (in particular under the stated moment), Parseval gives
$$
 N^{-2}\sum_{\xi\ne0}|\widehat{1_A}(\xi)\widehat{1_B}(\xi)\widehat{1_C}(\xi)|^2=o(1).
$$
This is an average of nonnegative real quantities. It supplies none of the exact balanced-projection identities used in §3. In the second case even this estimate need not hold. One stability consequence *in factor edit distance* is immediate: changing $o(p)$ points per factor in an exact bounded-level family leaves $\Omega(p)$ points in a plane of the union and an $\Omega(p)$ triple peak. Agreement of the output counts almost everywhere has not been shown to imply small edit distance.

**A self-convolution cannot even be asymptotically constant with controlled tails.** Let $k=|\Gamma|\asymp p$, $\mu=k^3/N$, and $Y$ be uniform. By Parseval and the power-mean inequality on the $N-1$ nonzero frequencies,
$$
 \operatorname{Var}(R_3(Y))
 =\frac1{N^2}\sum_{\xi\ne0}|\widehat{1_\Gamma}(\xi)|^6
 \ge\frac{(Nk-k^2)^3}{N^2(N-1)^2}
 =(1-o(1))\mu .
$$
Thus concentration at the mean outside $o(N)$ targets is impossible with a bounded triple cap or even one uniformly bounded positive exponential moment. Indeed bounded fourth moments make the variance contribution of any $o(N)$ exceptional set $o(1)$ by Cauchy–Schwarz. This argument uses the same Fourier factor three times.

Counting unordered multisets gives $|3\Gamma|\le\binom{k+2}{3}$. Moreover, **at** $k/p\to6^{1/3}$, families with a uniform positive exponential moment have hole density bounded away from zero. Otherwise pass to a subsequence of vanishing hole density. Only $O(k^2)$ targets have a witness with a repeated slot. At all other covered targets $R_3\ge6$. Hence $\mathbb E(6-R_3)_+\to0$. Its mean tends to 6, so $\mathbb E|R_3-6|\to0$. Uniform bounded fourth moments then imply convergence to 6 in $L^2$, contradicting the displayed variance. This extends the threshold obstruction to a moment tail permitting unbounded maxima. At a larger fixed density the argument allows a positive, nonconstant representation law. [Previous finite-cap threshold bound, §B](../w5_nonpoisson_cover/README.md)

**A necessary spectral test for arbitrary companion rows.** A plane containing $h$ points gives $T\ge h^3/p^2$. The all-parameter moment implies $T=o(\log p)$, so even without an explicit plane hypothesis $P=o(p)$. Every nonempty subfamily of such a row then has $o(p^2)$ balanced normals, uniformly over the choice of subfamily as $p$ grows. Indeed a subfamily of size not divisible by $p$ has none. Otherwise its size is $mp$ with bounded $m$, and any countersequence contradicts §3 for some fixed $m,\alpha$. Thus almost every normal is simultaneously unbalanced for any fixed number of nonempty subfamilies. This rules out decompositions that need a balanced normal from one of finitely many pieces in every direction. Mere positivity of a sumset has no such requirement.

**Cyclic reduction for the unrestricted question.** With no plane requirement, existence at order $p^3$ with bounded triple cap, or with all fixed moments and bounded pairs, is equivalent up to absolute enlargement factors for $H$ and $\mathbb Z/p^3$. Use three base-$p$ digits and the encoding $E$ of §1. For $D\subset H$ and $j=2,3$,
$$
 R_{H,j}(D;v)\le\sum_{0\le h_0,h_1<j}R_{\rm cyc,j}(E(D);E(v)+ph_0+p^2h_1),
$$
by raw digit excesses. Conversely
$$
 R_{\rm cyc,j}(E(D);n)\le\sum_{0\le c_1,c_2<j}R_{H,j}(D;E^{-1}(n)-(0,c_1,c_2))
$$
by incoming carries. Each target on the right of either inequality ranges bijectively over the whole group as the target on the left varies. This proves moment transfer by Hölder. For coverage from $H$ to the cyclic group adjoin all translates of $E(D)$ by $-ph_0-p^2h_1$, $0\le h_i\le2$, so one slot corrects the residue. In reverse adjoin all translates of $D$ by $(0,c_1,c_2)$, $0\le c_i\le2$. The finite-label bounds in §1 handle all mixed sums and carry every covered target across, also for power-saving holes. This reduction does not produce a cyclic ternary input. Plane occupancy on decoding would still need checking for the companion lift. [Prior digit-correction audit](../w4_weak_lift_audit/README.md)

**What can be constructed with uniform caps.** For every fixed $\delta>0$ there are $O_\delta(p)$-size rows missing at most $\delta p^3$ targets with $P,S,T=O_\delta(1)$. Take $K=\{(t,t^2,t^3)\}$ for $p>3$. Newton's identities recover the unordered multiset of three parameters from their three power sums, giving $T\le6$ and $|3K|=\binom{p+2}{3}$. Two powers give $S\le2$, and the univariate plane equation gives $P\le3$. Take $s$ random translates plus the original as in §1. The expected hole fraction is at most $(5/6)^s$. Choose $s=s(\delta)$ and fix a successful choice. All three caps follow from the fixed-label bounds. This gives a uniform finite-field approximation for each fixed accuracy. Taking $\delta=p^{-\eta}$ in this estimate would charge a growing number of translates and growing bounds. For ordinary full coverage without caps, the three coordinate axes already suffice with $3p-2$ points.

**What remains.** I have neither a construction nor a contradiction for $|\Gamma_p|\le C p$, $3\Gamma_p=H$, and bounded $R_3$ for general fixed $C$, even before requiring the small plane cap. Likewise unresolved here is a family with power-saving holes, bounded pairs, $P=o(\log p)$, and all fixed exponential moments uniformly bounded. The translate repair makes this latter existence problem equivalent to full companion coverage with possibly different constants. An unrestricted basis need not contain three subfamilies with constant colored convolution. The known finite-field results for sums of two elements and the Sidon three-basis results control different representation functions. [Haddad–Helou, finite-field additive bases](https://math.colgate.edu/~integers/a5cant2005/a5cant2005.pdf) · [Cilleruelo, Sidon and order-three bases](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sidonbases-PLMS-revisado.pdf)


## 6. Finite searches and certificates
The following rows have size $mp$ **per factor** on the colored side and $mp$ **in total** on the unrestricted side. The searches are separate. Every colored row listed has zero missing normals, constant cross count $m^3$, and three affinely spanning factors. In the tables $P,S,T$ without a subscript are statistics of the actual deduplicated set. All counts and plane incidences are integer computations.

| $p$ | $m$ | Factor plane caps | Sizes of $Z(A),Z(B),Z(C)$ | Union size | Union $P,S,T$ |
|---:|---:|:---|:---|---:|:---|
| 3 | 2 | 4,4,4 | 6,6,6 | 11 | 6,7,57 |
| 3 | 3 | 5,5,6 | 4,4,6 | 15 | 7,12,135 |
| 5 | 2 | 6,6,5 | 20,8,5 | 23 | 10,11,126 |
| 5 | 3 | 7,11,11 | 7,20,7 | 36 | 14,23,442 |
| 7 | 2 | 6,8,8 | 3,42,42 | 36 | 14,17,217 |
| 7 | 3 | 14,15,9 | 12,42,3 | 54 | 21,29,613 |
| 11 | 2 | 12,12,12 | 110,110,110 | 59 | 22,31,475 |
| 11 | 3 | 22,23,23 | 4,110,110 | 90 | 32,43,1056 |
| 13 | 2 | 14,14,14 | 15,156,156 | 71 | 26,37,619 |
| 13 | 3 | 27,26,27 | 23,24,156 | 108 | 37,49,1285 |

The colored walk starts from the skew-line example and proposes 2,800 two-point exchanges per case. For the changed factor it maintains exact balance on every normal left uncovered by the other two. It retains the lexicographically smallest (largest factor cap, sum of factor caps, union plane cap, triple peak, pair peak) seen. This move preserves the factor's first moment in the field and need not connect all legal factors. The Fourier cover and constant cross convolution were checked independently for the reported witnesses.

| $p$ | $m$ | Self-cover holes | $P$ | $S$ | $T$ | $\log\mathbb E e^{R_3}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 4 | 4 | 15 | 12.50 |
| 3 | 3 | 0 | 5 | 6 | 30 | 29.59 |
| 5 | 2 | 2 | 5 | 4 | 18 | 15.39 |
| 5 | 3 | 0 | 7 | 6 | 42 | 38.03 |
| 7 | 2 | 22 | 5 | 4 | 24 | 18.97 |
| 7 | 3 | 0 | 8 | 6 | 45 | 41.07 |
| 11 | 2 | 163 | 7 | 4 | 33 | 25.86 |
| 11 | 3 | 0 | 10 | 6 | 57 | 51.54 |
| 13 | 2 | 317 | 7 | 4 | 36 | 28.31 |
| 13 | 3 | 0 | 10 | 6 | 60 | 53.53 |

For unrestricted sets the search uses three random starts and 2,400 arbitrary one-point exchanges per start, with integer convolution updates and annealing score $120\,\#\text{holes}+T$. Positive hole counts are observed values, with no optimality certificate. The logarithms in the table use natural log and parameter 1. The stored histograms determine every other finite-parameter moment. Five finite histograms cannot certify uniformity along a prime sequence. [Search and seeds](rows.py) · [Coordinates, integer histograms and metrics](rows.json) · numerical record

**An exhaustive small-prime optimum.** At $p=3$, the minimum possible $\max(P(A),P(B),P(C))$ among exact triples is **4 for $m=2$** and **6 for $m=3$**. These optima concern the individual factor caps. They do not minimize the union triple peak. A cap $\le m$ would force every projection to be balanced, which is impossible for this size. For every cap from $m+1$ through the optimum, enumerate sets containing the affine frame $0,e_1,e_2,e_3$ and close their normal masks under coordinate swaps, a sign and a transvection generating $GL_3(3)$. This reduction is complete: cap $<3m$ forces affine span three, each factor can be translated independently, and mask closure restores all independent orientations. A mask can occur in any slot, and the bitwise union criterion is exact even with repeated factors. The counts of distinct realizable masks and the cover feasibility were as follows.

| $m$ | Cap | Masks | Three masks cover all 13 normals |
|---:|---:|---:|:---|
| 2 | 3 | 0 | no |
| 2 | 4 | 456 | yes |
| 3 | 4 | 13 | no |
| 3 | 5 | 339 | no |
| 3 | 6 | 989 | yes |

A second enumeration fixes only the origin, directly tests every choice of the remaining $3m-1$ points among 26, and checks all pairwise mask unions against all third masks. It reproduces each mask count and verdict. [Frame enumeration](small_exact.py) · [Certificates](small_exact.json) · [Independent enumeration and witness verification](verify.py) · Verification output

**Unrestricted-factor MILP.** As a separate search, each $x_{i,u}$ indicates factor membership and each projective normal is assigned to exactly one factor via binary $z_{i,\xi}$. For each plane impose
$$
 \sum_{u:\xi\cdot u=c} x_{i,u}+(P_0-m)z_{i,\xi}\le P_0,\qquad
 \sum_u x_{i,u}=mp.
$$
On an assigned normal, upper bounds of $m$ and the total force exact balance. This is an exact feasibility model for a prescribed largest individual cap $P_0\ge m$. Independent translations can normalize all factors at zero, and a common linear map fixes a frame in the first for $P_0<mp$. We tried $P_0=m+2$ in all ten cases, with a six-second limit per solve. HiGHS found a certified witness at $(3,2)$ and reached its limit without an incumbent in the other nine cases. Only the independent exhaustive calculation above proves infeasibility at $(3,3), P_0=5$. No infeasibility claim at $p\ge5$ follows from the solver. [MILP](cap_search.py) · [Solver states and incumbent](cap_search.json)

**Reproduction.** Run in this report's directory. Coordinates in the JSON are point IDs $p^2x+py+z$. The verification recomputes convolution by summing translations of integer arrays, uses a different normalization of projective normals for the witnesses, verifies the exact directional Parseval identity, and independently enumerates the small cap problem. Wall-clock-limited MILP outcomes may vary by machine.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 verify.py
```
