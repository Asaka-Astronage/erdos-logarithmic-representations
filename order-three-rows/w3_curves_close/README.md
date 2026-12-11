# The six-curve obstruction

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. The exceptional target is (2411,4319,4319) over the field of order 9011. Uniqueness refers only to the plane Y = Z.

**The swap union has a positive limiting miss density.** Its value is approximately `1.6660561785e-16` in three-space and `1.2907579860e-8` on the swap-fixed plane. These are Chebotarev densities for all sufficiently large primes, including the inert primes. At the inert prime **9011**, the plane has exactly one miss, **$2411, 4319, 4319$**. All 56 colored maps are finite étale over that point. This construction fails the power-saving miss requirement of `F3♭`.

**Theorem 2 extends to punctures and speed zeros.** For three nonplanar rational parametrizations of bounded degree, either an absolutely irreducible divisor defined over the ground field is contracted, or the generic étale fiber product has an absolutely irreducible off-diagonal component defined over the ground field. A contraction forces a rational fiber of size at least a constant times $p$. In the second case the energy is at least $2p^3-O_d(p^{5/2})$ and a positive fraction of targets is missed. Section 2 proves the dichotomy directly. The old full-domain collision argument also has a classical exact-tiling predecessor, Rédei's theorem. The prior check is in §3.

## 1. The six-curve union
Write $C_i(t)=(t,a_i t^2,P_i(t))$, $P_i(t)=c_i t^3+d_i t^2+e_i t$. In color order $0,1,2$, the rows $(a_i,c_i,d_i,e_i)$ are $(1,4,25,0),(-6,9,0,1),(15,36,-9,3)$. Colors $3,4,5$ are their swaps. A color multiset denotes one map with ordered parameter slots. Membership in at least one of these 56 images is exactly membership in the triple sum of the deduplicated union.

### 1.1 An explicit good hole

The scan uses the identity $\sum(Y_i-Z_i)=0$ on the fixed plane. Bucket the third color's parameters by $Y_i-Z_i$. For each pair of parameters, read the matching bucket and mark the target $(X,Y)$. Swapping all flags leaves this target fixed, so the 10 original types and the 18 types with two original slots suffice. The following counts are exhaustive on the plane. [Enumeration](plane_scan.cpp) · [Integer output](plane_counts.txt)

| $p$ | $(170/p)$ | Plane targets | Missed by $3K_p$ on the plane | Missed by the full union on the plane |
|---:|---:|---:|---:|---:|
| 71 | −1 | 5,041 | 51 | 0 |
| 127 | −1 | 16,129 | 160 | 0 |
| 199 | −1 | 39,601 | 377 | 0 |
| 251 | −1 | 63,001 | 596 | 0 |
| 307 | +1 | 94,249 | 942 | 0 |
| 401 | −1 | 160,801 | 1,530 | 0 |
| 499 | +1 | 249,001 | 2,254 | 0 |
| 9011 | −1 | 81,198,121 | 760,996 | 1 |

The 160 fixed holes at 127 are part of study 1's 320 common holes in all of three-space. For 9011 we independently evaluated the polynomial descriptions below at $(2411,4319,4319)$. Every leading coefficient is nonzero, every root polynomial is squarefree, every required quadratic pair discriminant is a unit on the root algebra, and the all-distinct same-flag change of variables is invertible there. These are open conditions giving explicit finite étale models of the **entire** fibers. Every type gives zero rational ordered inputs. [Witness verification](check_hole.py) · [Factor patterns for all 56 types](hole_certificate.txt)

### 1.2 Equations for all sheets

A swap of all flags exchanges $Y,Z$. Use it to put the majority of the slots in the original flag.

* **Repeated pair.** For two copies of $C_i$, let $r$ be the remaining slot with contributions $y_k(r),z_k(r)$ in the oriented coordinates. Put $s=X-r$, $a=a_i,c=c_i,d=d_i,e=e_i$ and $M=a s^2+y_k(r)-Y$. The pair parameters $t,w$ have sum $s$ and product $M/(2a)$. Their cubic sum gives the root equation
  $$
  F(r)=2a(c s^3+d s^2+e s+z_k(r)-Z)-(3cs+2d)M=0.
  $$
  Its degree is 3 for the same flag and 4 for opposite flags. For two equal colors and a distinct third color, the two ordered sheets above a root are obtained from the square root of
  $$
  (t-w)^2=K(r)/a,\qquad K(r)=2Y-a s^2-2y_k(r).
  $$
  For three copies of one color the cubic is the Newton polynomial of the three inputs up to a nonzero scalar. The ordered fiber consists of its six root orderings. A rational representation requires complete splitting.
* **All three original colors.** In the order $0,1,2$, use $(t_1,t_2,t_3)=x(30,-5,2)+u(3,-8,5)+v(3,-2,-1)$. Here $x=X/27, h=(810x^2-Y)/324=uv$. Put
  $$
  A=2916x+216,\quad B=30618x^2+4536x-5,\quad
  C=107163x^3+22464x^2+x+540h,\quad E=29160x^2+4320x+7-5832h.
  $$
  Direct substitution gives $Av^3+Bv^2+(C-Z)v+hE=0$. On $AhE\ne0$, each root gives exactly one ordered triple using $u=h/v$. study 1 derivation
* **Distinct original pair and a swapped singleton.** Set $r$ equal to the singleton parameter, $w=X-r-t$. The remaining equations are $q=A_0t^2+B_0t+C_0=0$ and $g=g_3t^3+g_2t^2+g_1t+g_0=0$, obtained by substituting $w$ into the $Y,Z$ equations. Here $A_0=a_i+a_j\ne0$. Reduce $A_0^2g\bmod q=Lt+H$. Thus
  $$
  L=g_3(B_0^2-A_0C_0)-g_2A_0B_0+g_1A_0^2,\qquad
  H=g_3B_0C_0-g_2A_0C_0+g_0A_0^2.
  $$
  The root polynomial $F=A_0H^2-B_0HL+C_0L^2$ has degree 9 in $r$. At a simple root $L\ne0$, since $L=0$ forces $H=0$ and a multiple root. Recover $t=-H/L$ and then $w$. Conversely $F(r)=0$ with $L\ne0$ gives both original equations at this $t$. The degree-nine coefficient comes from $C_0L^2$ and is nonzero since $c_i\ne c_j$ and the singleton cubic coefficient is nonzero.

In each description, inverting the leading coefficient and the indicated discriminants gives a monic separable algebra and explicit reconstruction. This proves the finite étale assertion in §1.1 and accounts for potential points escaping to infinity. The certificate polynomial for a repeated pair uses $K$ in place of $K/a$. The scalar $a$ is used when checking rational square classes.

### 1.3 A finite certificate for the joint Galois group

A witness in one characteristic determines a derangement in that characteristic's Frobenius coset. To transfer to **every large prime** and obtain the exact density, we compute the common monodromy over $\mathbb Q$. Restrict to the rational line
$$
  (X,Y,Z)=(11,b,7b+13).
$$
For the separate fixed-plane assertion use $(11,b,b)$ and keep one representative from each swap pair. The proof uses finite arithmetic modulo 1009. The algorithm below, the root equations above, and the full per-type results make the group calculation reproducible. [Certificate program](monodromy.py) · General line · Fixed-plane line

1. Form one $F_i(r,b)$ per type. Its degree $n_i$ is 3, 4 or 9. Its leading coefficient is a nonzero constant on each line, also modulo 1009. For each polynomial compute $D_i(b)=\operatorname{Res}_r(F_i,\partial_rF_i)$. For each type with a repeated pair and a different singleton, also compute $N_i(b)=\operatorname{Res}_r(F_i,K_i)$. The $D_i$ differ from discriminants by constant units. These polynomials include possible collisions of the chosen root coordinate, so counting simple private zeros is essential.
2. Each of the **56** polynomials $D_i$ and **30** polynomials $N_i$ has a simple geometric zero shared by none of the other 85 polynomials modulo 1009. The corresponding numbers on the fixed-plane line are **28** and **15**. The column `private_simple_deg` gives the degree of the surviving factor, positive in every row. To test this, remove $\gcd(f,f')$ from $f$, remove the gcd of the resulting quotient with $\gcd(f,f')$, then remove its gcd with every other listed polynomial in turn. All degrees are below the characteristic. Interpolation is exact. In $r$ the displayed bounds follow from the formulas, including $\deg_r L\le 3,\deg_r H\le 4$ in the cross case. In $b$, the coefficients of $F$ have degree at most 3 and those of $K$ at most 1. Thus $\deg_b D\le 3(2n-2)$ since the leading coefficient is constant, and $\deg_b N\le n+9$. The program uses at least these bounds plus one evaluation.
3. For each $F_i$, a squarefree irreducible specialization in $r$ modulo 1009 gives an $n_i$-cycle in its characteristic-zero arithmetic monodromy. For quartics a second specialization supplies a 3-cycle. For nonics a factor of degree 5 or 7 supplies an element of order divisible by 5 or 7. The two `at` columns give values of $b$. Factor degrees are certified by successive gcds with $r^{1009^j}-r$. An unramified specialization at an integer value of $b$, followed by unramified Frobenius at 1009 in that number-field splitting algebra, supplies the stated permutation. This argument only needs that particular $F_i$ to be separable at its specialization.
4. The characteristic-zero arithmetic action on each root set is primitive. The $n_i$-cycle gives transitivity, sufficient in prime degree 3. The only imprimitive transitive alternatives for degrees 4 and 9 preserve systems of two blocks of two or three blocks of three, respectively. Their orders divide $2^2\cdot 2!$ or $(3!)^3\cdot 3!$, excluding the additional factor patterns.
5. A private simple zero in step 2 lifts by Hensel's lemma over the unramified $1009$-adic field with the required residue field. The lifted root is algebraic over $\mathbb Q$, stays simple and avoids all the other polynomials. At a private $D_i$ zero, a polynomial with unit leading coefficient and discriminant of valuation one has exactly one simply ramified pair of roots. Over the strictly henselian discrete valuation ring, factors of residual multiplicity $m$ contribute at least $m-1$ to the discriminant valuation, and the unique double factor has quadratic discriminant of valuation one. Thus the **geometric** inertia on the quotient root sets is a transposition in that factor alone. Its conjugates by the joint arithmetic group remain geometric and trivial on all other root sets. The graph of the conjugate transpositions on that root set has an invariant partition by connected components. Primitivity makes it connected, so the edges generate $S_{n_i}$. Repeating for every $i$ gives the entire direct product on the quotient roots.
6. At a private simple $N_i$ zero, all quotient covers are unramified. In the strictly henselian local ring their roots separate, and the norm's valuation one means exactly one $K_i(r)$ has valuation one, the rest zero. Inertia flips the two ordered sheets above exactly that root and acts trivially on everything else. Conjugating gives each individual flip over that root set. The kernel therefore contains the entire product of $(C_2)^{n_i}$ over the repeated-pair types. Together with step 5 this gives the full product of $C_2\wr S_{n_i}$ in those coordinates and $S_{n_i}$ in the others. In a pure type $S_3$ acts on the six orderings. This product is the largest possible arithmetic group, so geometric and arithmetic groups coincide. One explicit simultaneous derangement in these coordinates takes a full cycle in each quotient root set and takes all pair flips trivial. In the pure factors a 3-cycle acts without fixed orderings.

The group of the restricted line maps into the group of the ambient common étale open by functoriality of finite étale covers, after removing finitely many points of the line. Since it already attains the upper bound, the same group holds in three-space. The identical argument in the fixed plane uses its 28 distinct covers. The characteristic-zero Galois torsor on a common open is geometrically integral. Spread its equations, the finite étale torsor structure, the actions and reconstructions over $\mathbb Z[1/M]$. Geometric integrality of the generic fiber persists after inverting finitely many further primes (constructibility of geometrically integral fibers and generic flatness). For every remaining prime the torsor is geometrically connected of the same degree, hence has exactly the certified geometric and arithmetic group. This gives the transfer between characteristics without assuming that inertness alone determines an unknown field of constants.

### 1.4 The limiting density

For $S_n$ acting on its roots let $d_n=\sum_{j=0}^n(-1)^j/j!$. For a repeated pair the singleton root must be fixed and the two sheets above it must be unswapped. Conditional on the quotient permutation, its $k$ fixed roots have independent uniform flips, so the chance of missing is $2^{-k}$. Averaging over $S_n$ gives $b_n=\sum_{j=0}^n(-1/2)^j/j!$ by the factorial moments of the fixed-point count. For a pure triple only the identity fixes an ordering. The table counts independent factors.

| Type | In three-space | On $Y=Z$ | Probability of a miss |
|---|---:|---:|---:|
| Pure triple | 6 | 3 | $5/6$ |
| Same flag, exactly two equal | 12 | 6 | $b_3=29/48$ |
| Same flag, three distinct | 2 | 1 | $d_3=1/3$ |
| Cross flags, repeated majority color | 18 | 9 | $b_4=233/384$ |
| Cross flags, distinct majority colors | 18 | 9 | $d_9=16687/45360$ |

Put
$$
 \eta=(5/6)^3(29/48)^6(1/3)(233/384)^9(16687/45360)^9.
$$
By finite-field Chebotarev and the product group, the number missed in three-space is **$\eta^2p^3+O(p^{5/2})$**. The number missed on the fixed plane is **$\eta p^2+O(p^{3/2})$**. The deleted loci cost $O(p^2)$ and $O(p)$, respectively. All constants are for these fixed curves. Numerically $\eta=1.2907579860\cdot10^{-8}$ and $\eta^2=1.6660561785\cdot10^{-16}$. In particular no cross-flag type covers all common holes. Independence here follows from the geometric group calculation. There is no effective onset claimed for the two asymptotics. [Entin, Theorem 3 and §4](https://arxiv.org/abs/1805.05454)


## 2. Punctures, speed zeros and exceptional fibers
**Extended theorem.** Let $k=\mathbb F_p$ and let $\gamma_i:U_i\to\mathbb A^3$ be rational parametrizations with geometrically nonplanar images, defined over $k$. Each $U_i$ is the affine parameter line with a divisor of bounded degree removed, including the affine poles. Bound all map and domain degrees by $d$, and take $p$ sufficiently large in terms of these bounds. Coefficients, punctures, and rational speeds may vary with $p$. Write $X=\prod U_i$, $\Phi=\sum\gamma_i$, and let $R$ count ordered parameter triples. A contracted divisor means a surface in $X$ with image closure of dimension at most one.

If there is no geometrically irreducible contracted divisor defined over $k$, then on a dense target open where $\Phi$ is finite étale, the off-diagonal fiber square has a geometrically irreducible component defined over $k$. In particular
\[
 \sum_v R(v)^2\ \ge\ 2p^3-O_d(p^{5/2}),\qquad
 \#\{v:R(v)=0\}\ \ge\ \frac{p^3-O_d(p^{5/2})}{D}.
\]
Here $D$ bounds the generic ordered degree. One may use $d^3$ for polynomials of degree at most $d$, and $(3d)^3$ if the common numerator and denominator degrees per rational slot are at most $d$. With separate degree bounds per coordinate, first take a common denominator. Conversely a geometrically irreducible contracted divisor defined over $k$ gives $\max R\gg_d p$. Thus **every triple in the question with uniformly bounded rational fibers has the stated energy and miss bounds**, with no hypothesis on the primitive Jacobian. For a given bound $K$ on the fibers, the prime threshold for excluding contraction may also depend on $K$.

The proof below also gives those bounds under the stated primitive-Jacobian hypothesis alone. It uses a frequency in the prime field, then passes to extensions of carefully chosen degrees. Nonconstancy of $R$ on a punctured domain by itself gives no collision.

### 2.1 A frequency whose three leading exponential sums are nonzero

Write $V_i=\mathbb P^1\setminus\{\text{geometric poles of }\gamma_i\}$. Passing from $U_i$ to $V_i$ adds only $O_d(1)$ geometric points. First exclude normals $n\in\mathbb A^3$ for which $f_i=n\cdot\gamma_i$ cancels the highest pole coefficient at any pole. These lie in a bounded union of proper geometric hyperplanes, also for nonrational poles. The scalar function now has precisely the poles of the vector function, of orders prime to $p$.

For all but $O_d(p^2)$ frequencies $n\in k^3$, each projection has a rational scalar collision on $U_i$. Here are the details. For one slot the projective direction of $\gamma(u)-\gamma(t)$ has rank-two differential whenever
\[
 P(t,u)=\det(\gamma'(t),\gamma'(u),\gamma(u)-\gamma(t))\ne0.
\]
In $P(t,t+h)$ the coefficient of $h^4$ is $-\det(\gamma',\gamma'',\gamma''')/12$. For a common denominator $Q$ this last determinant is the Wronskian of $Q,Q\gamma_1,Q\gamma_2,Q\gamma_3$ divided by $Q^4$ (coordinate subscripts in this sentence). This follows by the product rule, using that the Wronskian of $1,\gamma_1,\gamma_2,\gamma_3$ has first column $(1,0,0,0)$. Nonplanarity makes the four numerator polynomials independent. Row reduction on their coefficient vectors gives a basis with distinct degrees. Its leading Wronskian coefficient is a nonzero Vandermonde times the leading coefficients for $p$ larger than the degrees. Consequently $p^2-O_d(p)$ pairs on the punctured domain have rank two. Each projective direction has at most $O_d(1)$ such pairs by the isolated-point Bézout bound on its two defining secant equations. This gives a set of $s\gg_d p^2$ rational directions. On a random projective line their count has mean $s(p+1)/(p^2+p+1)$ and variance at most the mean, by counting incidences and ordered pairs of points. At most $O_d(p)$ projective lines miss the direction set. Lifting their normals to nonzero affine frequencies and taking all three slots proves the assertion. [study 2, Proposition 1](../w2_curves_nogo/README.md)

For any remaining nonzero $n$ and a nontrivial character $\psi:k\to\mathbb C^\times$, define
\[
 S_i(m)=\sum_{t\in V_i(\mathbb F_{p^m})}
       \psi\big(\operatorname{Tr}_{\mathbb F_{p^m}/k} f_i(t)\big).
\]
**Each $S_i(1)\ne0$.** Vanishing of an integral combination of the $p$ character values forces all multiplicities equal, by the prime cyclotomic polynomial. The domain has $p+1-s_i$ rational points, where $s_i$ counts rational poles. For large $p$ this positive integer is divisible by $p$ only when it equals $p$. In that case the collision just proved rules out equal multiplicities. The argument permits further exclusion of any bounded-degree proper closed frequency locus.

**Purity on the precise pole complement.** Each $S_i(m)=-\sum_j\alpha_{ij}^m$ with $|\alpha_{ij}|=\sqrt p$. To see this, take the smooth projective model of the Artin–Schreier cover $z^p-z=f_i(t)$. It is geometrically connected since a pole of order prime to $p$ rules out a geometric Artin–Schreier coboundary. Each geometric pole is totally ramified with one point above it fixed by the translation group. On the nontrivial character summand the boundary permutation spaces therefore vanish. The character decomposition of the étale cover of $V_i$ and the trace formula identify $-S_i(m)$ with the trace on the appropriate nontrivial summand of projective $H^1$ (choose the dual character according to the Frobenius convention). $H^0$ and $H^2$ have trivial group action. The Weil theorem for projective curves gives the asserted absolute values. On the original domain the sum differs by $O_d(1)$ for every $m$. Completing exactly the true pole complement here keeps spurious weight-zero boundary terms out of the nonvanishing argument. [Artin–Schreier exponential sums and zeta functions](https://people.maths.ox.ac.uk/lauder/papers/LWASNov21.pdf)

### 2.2 Fourier estimate for a boundary of dimension at most two

We give the sheaf-theoretic input explicitly. Let $h:E\to\mathbb A^3$ be quasi-finite of bounded algebraic complexity, where $\dim E\le2$. There is a proper closed subset of frequency space of bounded degree such that, for any $k$-frequency outside it and every $q=p^m$,
\[
 \left|\sum_{x\in E(\mathbb F_q)}
   \psi\big(\operatorname{Tr}_{\mathbb F_q/k}(n\cdot h(x))\big)\right|
 \ll_d q .
 \tag{1}
\]
The identity inclusion of a locally closed subset is allowed. The exceptional set can depend on the data and $\psi$. The degree bound, independent of $p$, is important because we choose $n$ over the **prime** field.

For a proof, take $\ell\ne p$ and $K=Rh_!\overline{\mathbb Q}_\ell[2]$ on the target. Quasi-finiteness and base change for compact supports give only the ordinary sheaf in degree $-2$, supported in dimension at most two. Hence $K\in{}^pD^{\le0}$ by the support definition of the upper perverse bound, and its weights are $\le2$. Apply the Fourier–Deligne transform with kernel $\mathcal L_{\psi(\langle n,v\rangle)}$ and shift $[3]$, without a Tate twist. It preserves the upper perverse bound and has weights $\le5$ here, by the weight bound for pushforward with compact supports. On the open where its ordinary cohomology sheaves are lisse, only degrees $j\le-3$ can be nonzero, again by the support bound in dimension three. Their stalk weights are at most $5+j\le2$. The trace formula gives (1), up to the irrelevant sign of the shifts. The same lisse open works over every extension. For uniformity, graphs and locally closed embeddings of bounded algebraic complexity have bounded sheaf complexity for their constant sheaves, by bounded-degree Betti estimates on linear sections. The six-operation bounds and the bounded complexity of the Fourier kernel then bound the transformed complex, including its generic total rank. Theorem 6.23 bounds the degree of the complement of its lisse open. This proves precisely the uniformity used here. [Sawin–Forey–Fresán–Kowalski, §§6.6, 7, including the Fourier transform example](https://arxiv.org/pdf/2101.00635) · [Fouvry–Katz, Fourier stratification](https://web.math.princeton.edu/~nmk/katzFouvry.pdf)

### 2.3 From the boundary estimate to a smooth collision

The derivative vectors of each slot span three-space over the algebraic closure. Otherwise a scalar rational function of bounded degree has derivative zero, hence is constant in sufficiently large characteristic, contradicting nonplanarity. Choosing the three tangents independently shows $\Phi$ dominant and generically étale. Take a nonempty bounded-complexity open $W$ of the target where it is finite étale of its generic degree, and let $B=\mathbb A^3\setminus W$. Such an open can be obtained by removing the images of the boundary of the projective graph and the critical locus, and shrinking to the generic finite locus. Graph closure, elimination, and fiber dimension loci in fixed ambient dimensions and bounded degrees have uniformly bounded complexity. The domain $\Phi^{-1}W$ is a geometrically irreducible open of $X$.

Suppose the off-diagonal fiber square over $W$ has no geometric component fixed by ground-field Frobenius. Let $H$ be the geometric monodromy on a sheet set $\Omega$ and let $\sigma H$ be the Frobenius coset. The $H$-orbits on distinct ordered sheet pairs are exactly those geometric components. For any finite $H$-set acted on by $\sigma$ normalizing $H$, the average number of fixed elements of $\sigma h$ over $h\in H$ equals the number of $\sigma$-stable $H$-orbits. Indeed each element of a stable orbit is fixed for a fraction equal to the reciprocal orbit size. Apply this first to distinct ordered pairs and then to sheets. The first average is zero, so **every** element of the coset fixes at most one sheet. The second average is one by geometric transitivity, so **every** element fixes exactly one. Consequently
\[
 R_m(v)=1\qquad(v\in W(\mathbb F_{p^m}),\ m\equiv1\bmod L),
 \tag{2}
\]
where $L$ is any multiple of the order of $\sigma$ in the constant quotient, and $R_m$ counts the original open-domain inputs. This uses only the finite étale fiber interpretation of Frobenius. [Guralnick–Tucker–Zieve, exceptional covers and fiber products](https://arxiv.org/pdf/math/0511276)

Let $T\subset X$ be the locus where $\Phi$ is not quasi-finite **at the input point**. Its dimension is at most two. Every two-dimensional geometric component is contracted. Indeed at a general point of such a component, every positive-dimensional fiber component through the point lies in $T$, hence locally in that surface. The surface therefore has positive-dimensional generic fibers over its image. Under the no-rational-contracted-divisor hypothesis, all surface components of $T$ have Frobenius orbit lengths greater than one. Enlarge $L$ by all these lengths. For $m\equiv1\bmod L$, a rational point on any of the surfaces lies on its intersection with a distinct conjugate. Those intersections and all smaller components have dimension at most one, so
\[
 |T(\mathbb F_{p^m})|=O_d(p^m).
 \tag{3}
\]

Now $E=\Phi^{-1}B\setminus T$ has dimension at most two, and $\Phi|_E$ is quasi-finite. Take a single $n\in k^3$ satisfying §2.1 and (1) for both $E\to\mathbb A^3$ and $B\hookrightarrow\mathbb A^3$. All exclusions together cost $O_d(p^2)$ frequencies. Let $S_i^U(m)$ be the sums on the original $U_i$. For $m\equiv1\bmod L$, factor the Fourier sum of the product domain and subtract the Fourier sum of the whole target, which is zero for $n\ne0$. Equation (2) cancels every term over $W$. Equations (1) and (3) on the boundary give
\[
 \left|\prod_{i=1}^3 S_i^U(m)\right|
 =\left|\sum_{v\in B(\mathbb F_q)}(R_m(v)-1)
               \psi(\operatorname{Tr}(n\cdot v))\right|
 =O_d(q),\qquad q=p^m .
 \tag{4}
\]

For this fixed $p,n$ put $\beta_{ij}=\alpha_{ij}/\sqrt p$. In the compact torus of all phases, arbitrarily large positive powers of the vector $(\beta_{ij}^L)_{ij}$ approach the identity simultaneously. This follows by pigeonholing powers in finer partitions of the torus, or by taking multiples of a period in the finite case. Along a sequence $m=1+Lk\to\infty$ we therefore have
\[
 q^{-1/2} S_i^U(m)\ \longrightarrow\
 -\sum_j\beta_{ij}=p^{-1/2}S_i(1)\ne0
\]
for every slot. The $O_d(1)$ differences between the original and completed domains vanish after normalization. The product has size at least a positive constant (allowed to depend on $p,n$) times $q^{3/2}$ along this sequence. This contradicts (4) **for the same fixed prime**. Hence there exists a Frobenius-stable geometric off-diagonal component over $W$. The extension argument proves descent to $k$ because the contrary assumption was precisely absence of a $k$-defined component.

The component is smooth and three-dimensional since the fiber product is finite étale over $W$. Uniform Lang–Weil on this bounded-degree component gives $p^3-O_d(p^{5/2})$ off-diagonal rational pairs on $W$. In particular there really is a rational collision with both Jacobians invertible for all sufficiently large $p$. The diagonal contributes $|X(k)|=p^3-O_d(p^2)$. On $W$ every count $r$ is at most $D$ by Bézout, so $r(r-1)\le D(r-1)_+$. The total excess $\sum_v(R(v)-1)_+$ equals $|X(k)|-p^3+\#\{R=0\}$ and $|X(k)|\le p^3$. This proves both bounds with the stated leading constants. No global Bézout bound on an exceptional fiber enters this summation. [Uniform Lang–Weil estimates](https://arxiv.org/abs/math/0405302)

### 2.4 Verifying the two hypotheses asked about

* **No rational absolutely irreducible component of the primitive determinant.** On the pole-free product, the actual determinant is the primitive determinant times the three one-parameter speed factors, up to units. Every contracted surface lies in the actual critical divisor. A geometric speed slice $t_i=c$ maps to a translate of the sum of the other two curves. This image has dimension two because two independently chosen tangents are generically independent. Thus a contracted divisor cannot be a speed slice. Any rational absolutely irreducible contracted surface would be a rational absolutely irreducible component of the primitive zero divisor on the open, contrary to hypothesis. Section 2.3 applies, even if distinct conjugate critical components intersect in rational points.
* **Uniformly bounded rational fibers.** A contracted absolutely irreducible surface defined over $k$ has $p^2-O_d(p^{3/2})$ rational points and its image closure has $O_d(p)$ rational points. Some fiber has $\gg_d p$ rational inputs. This excludes contraction for sufficiently large $p$ with a fixed multiplicity bound. Section 2.3 applies irrespective of which primitive components are rational and gives the proposed combined conclusion. This proof bypasses extending the local fold classification to rational maps. In the polynomial setting it agrees with the alternatives in the [audited Theorem D](../w1_review/README.md).
* **Point images and normalization.** The energy statement counts parameter triples, as in Theorem 2. The missed set is exactly the complement of the sum of the three parameter images. To treat the full rational points of an actual rational image curve, use its birational normalization parametrization. The boundedly many boundary and singular points at fixed degree change the sumset on $O_d(p^2)$ targets. For a multiple parametrization, replacing its rational parameter image by every rational point of its image curve can change the slot on many points, so the normalization step matters.

**Exact check with poles and zeros simultaneously.** On $p\equiv2\bmod3$ take $s^2=-3$ and let $A_i+sB_i=h_i(t+s)^3$, with the projective classes of $h_i$ representing the three cube classes of $\mathbb F_{p^2}^{\times}/\mathbb F_p^\times$. Integrate $(1-t^{-8})(A_i^2,A_iB_i,B_i^2)$ on $t\ne0$. The polynomial vector before multiplication has degree at most six, so the negative powers integrate without a logarithm. The primitive tangent classes are disjoint subsets of a nonsingular conic, hence three rational primitive columns are always independent. The tangent conic spans the plane of directions, so the integrated curves are nonplanar. There is a pole at zero and rational speed zeros at $t^8=1$. Direct counts follow. [Verification script](puncture_check.py) · Class representatives and output

| $p$ | Speed zeros per slot | Domain triples | Misses | Maximum $R$ | $\sum R^2$ |
|---:|---:|---:|---:|---:|---:|
| 41 | 8 | 64,000 | 27,416 | 9 | 123,544 |
| 71 | 2 | 343,000 | 137,074 | 7 | 670,530 |


## 3. Prior overlap
**The original Theorem 2 has a short proof from classical ingredients.** Rédei's 1965 theorem says that a normalized exact factorization of a finite abelian group into sets of prime cardinalities has a subgroup as one of its factors. If the full-domain parameter sum were bijective, each slot would have $p$ distinct image points. Translating the three sets separately to contain zero gives an exact factorization of $\mathbb F_p^3$. One translated slot would be a line. For $p$ sufficiently large, a bounded-degree nonplanar curve cannot have all its rational parameter values in a line, by the univariate degree bound for a plane containing that line. Thus a rational collision exists. Under study 2's everywhere-invertible rational Jacobian hypothesis, its smooth fiber-product and Lang–Weil argument immediately gives the **entire original energy and miss conclusion**. Rédei already supplies the nonbijectivity step without using a Wronskian. [Rédei, 1965](https://doi.org/10.1007/BF01904843) · [Corrádi–Szabó, proof of Rédei's theorem](https://msp.org/pjm/1989/140-1/pjm-v140-n1-p04-p.pdf)

**A second substantial prior subcase is a globally finite sum map.** Lenstra's proposition for finite generically étale maps between normal geometrically irreducible varieties gives bijectivity on rational points for an exceptional cover. On an affine punctured parameter line each slot has at most $p$ inputs. If any rational parameter is deleted, equality of the total domain and target cardinalities already fails. Otherwise an exceptional finite map would give the exact tiling excluded above. Thus the globally finite case of the strengthened result, even with rational speed zeros, follows from Lenstra, Rédei and Lang–Weil. Global finiteness over the whole affine target is a stronger condition than bounded rational fibers. Section 2 treats the boundary where points can escape to infinity and controls possible nonrational contractions. [Guralnick–Tucker–Zieve, Lemmas 4.1–4.3 and Proposition 4.4](https://arxiv.org/pdf/math/0511276)

**Theorem 8's degenerate projected fiber is explicitly in prior work.** González-Riquelme and Oliveira e Silva calculate the three-fold convolution of the finite-field parabola. Their Proposition 3.3, equation (3.13), gives exactly one ordered triple over $3Y=X^2$ on $q\equiv2\bmod3$ and $2q-1$ on $q\equiv1\bmod3$. The equal-parameter triple realizes the unique one. For lifts $(t,t^2,f_i(t))$ this immediately bounds the occupied points on the cylinder by $O_m(p)$. study 2's further step is to prove that the generic point of this cylinder is in the common **finite** étale locus for every lift, including control of the fiber at infinity, and thereby amplify a cylinder hole to positive density throughout three-space. The cited convolution theorem is in two target dimensions. [González-Riquelme–Oliveira e Silva, §3.2](https://arxiv.org/pdf/2405.16647) · [study 2, Theorem 8](../w2_curves_nogo/README.md)

**Local corpus checked.** I checked the ET canon and its bibliography, searched the text and metadata collections under its four library directories and the canon root for secant directions, Wronskians, exceptional covers, Frobenius derangements, parabolic projections and parabola constructions, then inspected the relevant neighboring sources. I also checked the prior directory's three Cinna notes, MacKenzie's summary and its recent-search inventory. The canon centers on integer bases, finite group constructions and representation functions. Ruzsa's two-dimensional parabola construction gives a positive order-two covering result. Konyagin–Lev study perfect order-two bases in infinite groups and discuss the finite-field constructions. MacKenzie's order-$r$ result builds a basis with second moment $O(x\log x)$ using rotated digit graphs and carry transfers. Local ET canon · [Ruzsa, *A just basis*](https://doi.org/10.1007/BF01302934) · Konyagin–Lev · MacKenzie snapshot · Recent-search inventory

Cinna Davis's **#802** is a research claim concerning **Erdős problem #1192**. Its exact-factorization note uses cyclotomic divisibility of Fourier masks in cyclic prime-power groups and proves a quantitative lower bound on the energy of the **union** of the factors. Its vector-transfer note upgrades a power-saving almost-cover by adding boundedly many translates and transfers vector covers with controlled energy to cyclic groups. Those are direct methodological and target-condition overlaps. They allow arbitrary digit sets and address a different energy from the off-diagonal pairs in one ordered curve map. The checked sources yielded no statement of the general nonproper, punctured, single-triple theorem or of Theorem 8's arbitrary-polynomial-lift positive-density conclusion. This finding is limited to the sources checked. [Public #802](https://github.com/1337isnot1337/solved-conjectures/issues/802) · Main local note · Exact factorizations · Vector transfers

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs. The first command checks the obstruction at 9011. The second independently enumerates small-field fibres. To repeat the entire fixed-plane census, run `c++ -O3 -std=c++17 plane_scan.cpp -o plane_scan` and then `./plane_scan 9011`.

```sh
python3 check_hole.py
python3 check_hole.py --cross-check
```
