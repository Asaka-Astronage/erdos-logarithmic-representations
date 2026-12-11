# Algebraic curve sums over prime fields

Research draft. The integer transfer is conditional on a uniform sequence of rows with the stated bounds. Finite computations concern only the displayed parameters. No formal A/B/C grade, Lean formalization or independent ChatGPT web review is recorded for this note. Read the six-curve obstruction alongside the later explicit witness.

**The arbitrary-union theorem remains open. Branch support alone cannot prove it.** A nodal cubic gives non-Veronese triples with no rational Jacobian zeros, even for degree-nine rational curves with two poles. These examples have positive colored miss density. In the other direction, two bounded-fiber polynomial cubic triples can have **identical complete affine branch support and opposite quadratic twists at a common fold**. Their combined colored image still misses at least \(p^3/12-O(p^{5/2})\).

| Question | Result |
|---|---|
| Can a polynomial colored map with nonzero Jacobian at every rational input be exceptional? | **No** for three nonplanar bounded-degree parametrizations on the full prime field. The energy is at least \(2p^3-O_d(p^{5/2})\), in every fixed degree. |
| Does removing a common scalar polynomial from the torus construction help? | **No** for the two nodal-cubic constructions below. They have no common nonconstant proportional scalar polynomial or rational function in the displayed parameters. Simultaneous noninjectivity of scalar projections is a different condition. |
| Does Neon's anisotropic blowdown cover after including all mixed and pure triples? | **No**. The full two-curve union misses at least \(p^3/24-O(p^{5/2})\), uniformly in the admissible coefficients. |
| Can the degree-three cover of K and a degree-two cancellation cover realize the \(S_3\) covering action? | **No** for the degree-two family tested below, including its affine images. The combined miss density is \(1/6+O(p^{-1/2})\). The cubic needs a quadratic partner of the **same** discriminant square class. |
| Does the elliptic twist pair work? | **No** for the full union on \(p\equiv2\bmod3\), for every squarefree cubic or quartic right-hand side in §5. Any two colored types have positive joint miss density on both prime classes. |
| What does Theorem F give for arbitrary unions? | An individual obstruction. An uncontracted simple fold supplies a 2-cycle on its own ramified sheets. The other sheets, other covers and joint Frobenius action remain to be determined. §6 gives an exact good-target test and proves the arbitrary-\(m\) bound for translates of one polynomial cubic on all large primes and, on inert primes, for arbitrary curves sharing the projection \((t,t^2)\). |

Here \(R(v)\) counts ordered **parameter** triples for a specified color assignment. For the full union we count ordered triples of **points** after deduplication. A branch divisor below refers to the reduced divisorial support in the affine target unless multiplicities or a quadratic field are specified. All constants are uniform in bounded-degree coefficients. All theorems concern sufficiently large \(p\) under their stated congruences.

## 1. A scalar-projection obstruction independent of the tangent curve
**Proposition 1.** For a nonplanar polynomial map \(\gamma:\mathbb A^1\to\mathbb A^3\) of degree at most \(d\), at most \(O_d(p)\) of the \(p^2+p+1\) projective normals \(n\) make \(n\cdot\gamma(t)\) injective on \(\mathbb F_p\). In particular, any fixed number of such curves admit a common normal for which every projection has a collision.

**Proof.** The secant-direction map sends \((t,u)\) to \([\gamma(u)-\gamma(t)]\). Its differential has rank two wherever
\[
 P(t,u)=\det(\gamma'(t),\gamma'(u),\gamma(u)-\gamma(t))\ne0.
\]
The coefficient of \(h^4\) in \(P(t,t+h)\) is \(-\det(\gamma',\gamma'',\gamma''')/12\). The latter determinant is a nonzero polynomial. Indeed, eliminate leading terms by a linear change of coordinates and subtract constants, giving distinct positive degrees \(e_1,e_2,e_3\le d\). The leading Wronskian coefficient is a product of the leading coefficients, the \(e_i\), and their Vandermonde, up to sign. Hence all but \(O_d(p)\) affine parameter pairs have rank two. Two linear equations cutting out a direction pull back to equations of degree at most \(d\). Their rank-two solutions are isolated, so Bézout bounds their number by \(d^2\) even if the fiber also contains curves. The set \(S\) of rational secant directions thus has size \(s\gg_d p^2\).

For a uniform projective line \(L\) in the direction plane, put \(k=|L\cap S|\), \(N=p^2+p+1\). Incidence counting gives \(\mathbb E k=s(p+1)/N\) and \(\mathbb E[k(k-1)]=s(s-1)/N\). Thus \({\rm Var}(k)\le\mathbb E k\), and \(O_d(p)\) lines miss \(S\). Every line meeting \(S\) gives a scalar collision for its normal. Taking the union of the exceptional sets of normals proves the assertion. ∎

The secant count also applies to bounded-degree rational parametrizations after omitting \(O_d(1)\) poles. Indeed the Wronskian of \(1,\gamma_1,\gamma_2,\gamma_3\) is the polynomial Wronskian of \(Q,Q\gamma_1,Q\gamma_2,Q\gamma_3\) divided by \(Q^4\), for a common denominator \(Q\). This identity follows by triangular row operations using the product rule. The four numerator polynomials are linearly independent by nonplanarity, and reducing them to distinct degrees proves nonvanishing in large characteristic. Clearing denominators in the secant equations only changes their bounded degrees. Thus even on a punctured domain almost every normal gives a scalar collision.

**Theorem 2.** Suppose each \(\gamma_i\) satisfies Proposition 1 and the **actual** Jacobian of \(\Phi=\sum_i\gamma_i\) is invertible at every rational parameter triple. Put \(D=d^3\). Then
\[
 \sum_v R(v)^2\ \ge\ 2p^3-O_d(p^{5/2}),\qquad
 |\{v:R(v)=0\}|\ \ge\ (p^3-O_d(p^{5/2}))/D .
\]

**Proof.** Choose a common normal from Proposition 1 and a primitive \(p\)-th root of unity \(\zeta\). Each sum \(\sum_t\zeta^{n\cdot\gamma_i(t)}\) is nonzero. Otherwise its multiplicity polynomial of degree at most \(p-1\) is a multiple of \(1+z+\cdots+z^{p-1}\). Its coefficient sum is \(p\), so every coefficient is one, contrary to the collision. The product of the three sums is a nonzero Fourier coefficient of \(R\) at a nonzero frequency. Thus \(R\) is nonconstant. Its mean is one, giving two distinct rational parameter triples over one target.

At this pair the three equations of \(\Phi(x)=\Phi(x')\) have independent differentials. There is a unique geometric component through the rational point, of dimension three, defined over \(\mathbb F_p\) and distinct from the diagonal. Removing its intersection with the diagonal and applying uniform Lang–Weil gives \(p^3-O_d(p^{5/2})\) off-diagonal pairs. Every rational point in a fiber of \(\Phi\) is isolated, so \(R(v)\le D\). Sum \(r(r-1)\le D(r-1)\) over occupied targets. The total excess above one equals the number missed. ∎ [Uniform point estimates](https://arxiv.org/abs/math/0405302)

The proof distinguishes two meanings of “common scalar projection.” Proportional univariate functions \(n\cdot\gamma_i\) are a special algebraic identity. A single \(n\) giving three noninjective functions is unavoidable here and suffices. The Fourier argument uses exactly \(p\) inputs per color. The energy argument uses a smooth rational collision. A zero-free **primitive** Jacobian alone allows rational zeros of the omitted speed factors.


## 2. Non-Veronese constructions
### 2.1 Degree nine with poles at zero and infinity

**Construction and proof.** Let \(p\equiv1\bmod15\), let \(h_1,h_2,h_3\) represent the three cube classes in \(\mathbb F_p^\times\), and choose \(-\lambda\) a noncube. For \(t\ne0\) set \(z_i=h_it^3\). Prescribe the derivatives
\[
 \gamma_i'(t)=r_i t^{e_i}(1,z_i,z_i^2+\lambda/z_i),
 \qquad (e_1,e_2,e_3)=(0,0,1).
\]
The nonzero constants \(r_i\) are specified below. In projective coordinates the tangent parametrization is \([z:z^2:z^3+\lambda]\). It is birational by the ratio of the middle and first coordinates. Its homogeneous sections have degree three and no common zero. The points \(0,\infty\) are identified and their two tangent directions there are distinct, so the image is a nodal plane cubic. Three distinct torus points on a line satisfy \(z_1z_2z_3=-\lambda\), by the constant and leading terms of the line section. A section with zero cubic coefficient cannot have three distinct torus roots. Our \(z_i\) are distinct, and their product is a cube. Hence the Jacobian never vanishes on the rational domain. Over the algebraic closure its zeros on the torus are the pair equalities and the product relation. Each splits into three conjugate components after substituting \(h_i t_i^3\). The Gauss cubic spans the plane, proving nonplanarity of all three integrated curves.

Without \(r_i\), the first two curves have coordinates
\[
 (t,\ h_i t^4/4,\ h_i^2t^7/7-\lambda/(2h_i t^2)).
\]
The third has coordinates \((t^2/2,h_3t^5/5,h_3^2t^8/8-\lambda/(h_3t))\). The pole divisors of the linear systems have degree \(7+2=8+1=9\). Both parametrizations are birational (use \(t\), or \(t^2,t^5\)). The nonconstant exponents in the first two are \(1\bmod3\), and in the third they are \(2\bmod3\). Thus even independently chosen scalar functionals cannot yield identical nonconstant functions up to scaling and addition of constants in these parameters.

Here is an explicit smooth collision, which also specifies the remaining choices. For the first two curves take the chord from \(-1\) to \(1\), and for the third from a primitive fifth root \(\xi\) to \(1\). Before applying \(r_i\) these lie in \(Y=0\). The first two are \((2,0,2h_i^2/7)\) with distinct slopes, since \(\pm1\) are cubes. The third has nonzero \(X=(1-\xi^2)/2\), and its \(Z\) has nonzero coefficient \(-(1-\xi^{-1})/h_3\) in \(\lambda\). Exclude the at most two \(\lambda\)'s making it parallel to either of the others. There are still noncube choices of \(-\lambda\). With \(r_3=1\) the equation that the three scaled chords sum to zero has a unique solution \(r_1r_2\ne0\).

Apply the smooth-collision argument of Theorem 2 on \((\mathbb G_m)^3\). Clearing the three denominators in each coordinate equation gives total degree at most 27, so \(D=27^3\) bounds the isolated points of every fiber. The diagonal has \((p-1)^3\) rational points. Consequently \(\sum R^2/p^3\ge2-O(p^{-1/2})\) and the missed fraction is at least \(1/D-O(p^{-1/2})\). Indeed the total excess on occupied targets is at most the missed count when the input size is at most \(p^3\). This gives both geometric features sought in the question and an explicit reason the cover still fails.

In fact **every** choice of nonzero speeds \(r_i\) and allowable \(\lambda,h_i\) in this degree-nine family has a smooth rational collision for sufficiently large \(p\equiv1\bmod15\). To see this without tuning any coefficient, compare parameters \((t_1,t_2,t)\) with \((-t_1,-t_2,\xi t)\). Their \(Y\)'s agree automatically. Write \(t_1=s t^2,\ t_2=(\alpha s+\beta)t^2\), where
\[
 \alpha=-r_1/r_2,\qquad \beta=-r_3(1-\xi^2)/(4r_2).
\]
This matches their \(X\)'s. The remaining equation, with \(w=1/t\), is
\[
 F(s)=Cw^6+Dw^{15},\qquad
 F(s)=\tfrac27\big[r_1 h_1^2s^7+r_2h_2^2(\alpha s+\beta)^7\big],
\]
where \(C=-r_3h_3^2(1-\xi^8)/8,\ D=r_3\lambda(1-\xi^{-1})/h_3\) are nonzero. The leading coefficient of \(F\) is nonzero, since its vanishing would give \((h_1/h_2)^2=(r_1/r_2)^6\), impossible in the cube-class group. The two polynomial maps to the line have coprime degrees seven and fifteen. Even after extending constants to the algebraic closure their function fields are linearly disjoint because the degree of a compositum is divisible by both degrees and bounded above by their product. Consequently the displayed curve is geometrically irreducible (both polynomial covers are finite free, so there are no vertical components). Lang–Weil gives \(p-O(\sqrt p)\) rational pairs after deleting the finitely many points with \(ws(\alpha s+\beta)=0\). Each gives a collision inside the smooth locus. The same energy and miss bounds therefore hold for the entire family on these primes.

### 2.2 Full-domain polynomial example on the nonsplit torus

Let \(p\equiv2\bmod3\), \(s^2=-3\), and use the conjugation \(s\mapsto-s\). Choose \(g_i\) such that \(g_i/\bar g_i\) represent the three cube classes of the norm-one group \(T\subset\mathbb F_{p^2}^\times\), and choose \(c\) with \(-\bar c/c\) a noncube there. These choices exist since \(x\mapsto x/\bar x\) has image \(T\), of order \(p+1\). Put \(U=g_i(t+s)^3,\ V=\bar g_i(t-s)^3\). Use the three derivative coordinates
\[
 ((U^2V+UV^2)/2,\ (U^2V-UV^2)/(2s),\ (cU^3+\bar cV^3)/2).
\]
Multiply the second **color's whole vector** by \(t^2+3\), and integrate with zero constants. The coefficients descend to \(\mathbb F_p\). The degrees are \(10,12,10\), since the first two leading coefficients cannot both vanish. On rational inputs \(U,V\) and the speed are nonzero. Over the quadratic field, a projective coordinate change gives \([z:z^2:cz^3+\bar c]\) for \(z=U/V\). The same three-class and product argument gives a nodal cubic and zero rational Jacobian zeros on all of \(\mathbb F_p^3\). Multiplying by the speed preserves the primitive tangent direction. In this bounded-degree family, absence of rational zeros also excludes any rational absolutely irreducible component of the primitive divisor for large \(p\), by Lang–Weil.

At \(t=-s\), the possible vanishing orders of nonzero scalar combinations of the three unscaled sections are \(0,3,6\), as one sees in the basis \(cU^3+\bar cV^3,UV^2,U^2V\). In the second color they become \(1,4,7\). Differentiation therefore rules out a proportional nonconstant scalar projection across the three integrated curves in these parameters. Theorem 2 proves a miss fraction at least \(12^{-3}-O(p^{-1/2})\). This works for every sufficiently large prime in the stated class. Neither construction requires the Veronese identity used in the earlier degree-seven argument.


## 3. The full anisotropic blowdown union
**Theorem 3.** Let \(C=(t,t^2,t^3)\), \(D=(u,au^2,bu^3)\), \(ab\ne0\), \(2b+3a+1=0\), and \(-(2a+1)\) nonsquare. The union has bounded ordered representation counts, and
\[
 |\mathbb F_p^3\setminus3(C\cup D)|\ \ge\ p^3/24-O(p^{5/2}).
\]

**Proof.** For two standard slots and one slot with quadratic and cubic coefficients \(c,e\), respectively, put \(u\) in the singleton slot, \(S=X-u\), and write the target in standard coordinates as \((X,y,z)\). The other two inputs have sum \(S\) and product \((S^2+cu^2-y)/2\). Their cubic sum gives
\[
 0=L u^3-3(1+c)Xu^2+3(X^2-y)u-X^3+3Xy-2z,\qquad L=1+3c+2e. \tag{1}
\]
In \(CCD\) use \((c,e,y,z)=(a,b,Y,Z)\), so \(L=0\) and \(a\ne-1\). Its quadratic discriminant is
\[
 Q=9(X^2-Y)^2+12(1+a)X(-X^3+3XY-2Z).
\]
It is geometrically irreducible, being linear in \(Z\) with coefficient proportional to \(X\) and constant term restricting to \(9Y^2\) at \(X=0\). The generic ordered degree is four. Indeed the quotient by swapping the first two slots has degree two by (1), and adjoining the two ordered roots over the symmetric function field is another degree two. Every rational fiber has at most four inputs unless (1) vanishes identically. That requires \(X=Y=Z=0\), where the squared difference of the two standard inputs is \(-(2a+1)u^2\). Only the zero input survives there. Over the algebraic closure the two lines at this target account for the blowdown.

For \(DDC\), rescale \(y=Y/a,z=Z/b,c=1/a,e=1/b\). Now
\[
 L=\frac{3(a+1)^2}{a(3a+1)}\ne0 .
\]
The singleton cover is an \(S_3\) cubic, already geometrically. Over \(\overline{\mathbb F}_p(X,Y)\), (1) gives a degree-three polynomial map of the \(u\)-line to the \(Z\)-line. It is transitive and has two distinct simple critical points with distinct critical values generically. Equivalently, translating \(u\) removes its square term and gives a cubic with nonzero linear term. Its discriminant \(H\) is quadratic in \(Z\) with constant leading coefficient. Its two critical values coalesce exactly where
\[
 (1+c)^2X^2-L(X^2-y)=0,\qquad\text{that is, }Y=-X^2/3 .
\]
Their squared difference is a nonzero constant times the **cube** of this linear-in-\(Y\) expression, as follows from evaluating a depressed cubic at its two critical points. Thus \(H\) is geometrically irreducible as a polynomial in \(X,Y,Z\), and occurs to odd order in the sign class.

For \(CCC\), the first three power sums determine the elementary symmetric functions by Newton's identities. A rational representation requires the monic cubic of the three inputs to split completely, hence its discriminant \(H_C\) to be square on the étale open. The same holds for \(DDD\) with \(H_D\) evaluated at \((X,Y/a,Z/b)\). Each discriminant is an irreducible quadratic in \(Z\) over \(\overline{\mathbb F}_p(X,Y)\) with constant leading coefficient. Indeed, after centering the three roots the discriminant has the form \(-4P^3-27T^2\) with \(P\) linear in \(Y\), \(T\) linear in \(Z\). Its two \(Z\) roots coincide along \(Y=X^2/3\) and \(Y=aX^2/3\), respectively. These differ from the locus for \(H\) since \(a\ne-1\). They distinguish \(H_C,H_D\) unless \(a=1\). In that case \(b=-2\), and restricting to \(X=0\) scales the coefficient ratio of \(Z^2\) and \(Y^3\) by \(1/4\). The divisors are still distinct. The \(Z\)-linear \(Q\) differs from all three.

The four distinct odd prime divisors prove independence of the four square classes \(Q,H_C,H_D,H\), even over the algebraic closure of the constants. The only possible nontrivial abelian subextension of the splitting field of (1) for \(DDC\) is its sign field. It therefore intersects the multiquadratic field for \(Q,H_C,H_D\) trivially. Thus the joint geometric and arithmetic group on these tests is \(S_3\times(C_2)^3\). Prescribe a 3-cycle in the cubic and three negative quadratic signs. This prevents a singleton root for each mixed type and complete splitting for both pure types. Uniform finite-field Chebotarev gives density \((2/6)2^{-3}=1/24\) for these simultaneous exclusions, with count error \(O(p^{5/2})\). Its uniformity applies to this bounded-degree family as \(a\) varies. Finally (1) gives at most six ordered inputs for \(DDC\), and each pure type has at most six by Newton's identities. Summing over ordered colors bounds the full point multiplicity, for instance by \(6+6+3(4+6)=42\). ∎ [Uniform Chebotarev, Theorem 3](https://arxiv.org/pdf/1805.05454)


## 4. Identical branch divisors and opposite local twists for polynomial cubics
**Theorem 4.** Put \(M(t)=(t,t^2,t^3)\) and let a weight \(a\) denote the curve \(aM\). The triples of weights \((2,2,1)\) and \((1,1,3)\) have the same entire reduced affine branch divisor. Along one irreducible component their transverse quadratic forms differ by the constant square class of \(3\). At primes with \(3\) nonsquare the local splitting tests are opposite. The joint colored miss count is nevertheless at least \(p^3/12-O(p^{5/2})\). The ambient union of the three curves \(M,2M,3M\) has uniformly bounded representation counts for *all* types.

**Proof of branch equality.** For any triple using weights \(1,2,3\), the homogeneous forms \(\sum w_it_i^j,\ 1\le j\le3\), have only the origin as common zero. Group the nonzero parameters by their distinct values. If there are \(r\) groups, the first \(r\) moment equations have coefficient matrix equal to a Vandermonde matrix times an invertible diagonal matrix. They would force a nonempty sum of weights to vanish, impossible for \(p>9\). The quotient by the three positive-degree homogeneous forms is finite dimensional. By induction on degree, homogeneous lifts of a basis generate the polynomial ring as a module over the subring generated by the forms. This proves finiteness. Bézout bounds each fiber by six. The Jacobian is a nonzero constant times the Vandermonde of the parameters. Thus all affine branch components come from pair equalities.

For collapsed pair weight \(s\), singleton weight \(w\), and \(W=s+w\), the corresponding surface \(B_{s,w}\) is parametrized by \(sM(u)+wM(v)\). Put
\[
 A=WY-X^2,\qquad T=W^2Z-3WXY+2X^3.
\]
Then \(A=sw(u-v)^2\) and \(T=sw(w-s)(u-v)^3\). For \(s\ne w\) the surface has irreducible equation \(swT^2=(w-s)^2 A^3\), and \(T/((w-s)A)\) recovers \(u-v\), giving birationality. In both triples \(W=5\) and the unordered cuts are exactly \(\{1,4\},\{2,3\}\). The two surfaces are distinct since their ratios \((w-s)^2/(sw)\) are \(9/4,1/6\) in large characteristic. This proves equality of the complete supports.

**Local square class and inertia.** Along \(B_{4,1}\) compare the pairs \((\alpha,\beta)=(2,2),(1,3)\), with the same \(u,v\) on the branch. Write their inputs as \(u+\beta h/s,u-\alpha h/s\), \(s=\alpha+\beta\). The displacement from \(sM(u)+M(v)\) is
\[
 \frac{\alpha\beta}{2s}M''(u)h^2+O(h^3).
\]
A local equation of the common branch surface has differential annihilating \(M'(u),M'(v)\) and nonzero on \(M''(u)\) for general \(u\ne v\). Indeed its normal \(n\) gives \(n\cdot M'(t)\) proportional to \((t-u)(t-v)\). Thus the ratio of the quadratic coefficients is \(3/4\) in the *same* residue field \(\mathbb F_p(u,v)\). It stays nonsquare there when \(3\) is nonsquare in \(\mathbb F_p\). The index is two on each ramifying sheet. The first cover has one diagonal dominating \(B_{4,1}\), the second has two, each birational onto the surface. Consequently a geometric inertia generator acts by one transposition in the first degree-six action and two disjoint transpositions in the second. This calculation identifies the sense in which the local twists are opposite. Unramified sheets can still provide rational inputs.

**Two pure diagonals can also have opposite twists.** Use \((1,1,6)\) and \((3,3,2)\) and collapse the repeated slot in each. Their surfaces are both \(B_{2,6}\), with \(u,v\) interchanged. The same normal satisfies \(n\cdot M''(v)=-n\cdot M''(u)\). For a pair of equal weights \(a,a\), its coefficient above is \(a/4\). The ratio at the common surface is therefore \(-3\). This gives opposite pure-diagonal twists on \(p\equiv2\bmod3\). The Vandermonde argument again bounds every fiber for the underlying finite set of positive weights in large characteristic.

**Joint misses in the first example.** Each map with two repeated colors has at most \((p^3+p^2)/2\) input orbits under interchanging the repeated slots. For \((2,2,1)\), take the fold where a weight-two slot and the weight-one slot agree and the other slot is distinct. It gives a three-dimensional geometrically irreducible component defined over \(\mathbb F_p\) in the self-fiber product distinct from both the diagonal and the graph of swapping the two repeated slots. The generic point of this fold is rational over its geometric divisor's function field, the first derivative has rank two, and the transverse quadratic coefficient above is nonzero. Use two independent target coordinates as source coordinates and a transverse parameter \(h\) for the third source coordinate. In the completed fiber product the two common coordinates match. The difference in the remaining coordinate is divisible by \(h-h'\). The residual equation has a nonzero linear derivative in \(h'\) at the fold by the nonzero second derivative. It gives a unique smooth residual branch there, defined over the residue field, distinct from the diagonal. Equivalently the completed transverse model after étale coordinate choices is the difference of two squares. Descent of the unique residual branch along the geometrically irreducible rational fold gives a Frobenius-stable geometric component. It cannot be the swap graph, which does not contain that generic diagonal point. Uniform Lang–Weil after deleting the two graphs gives at least \(p^3-O(p^{5/2})\) ordered pairs from different slot orbits.

If \(n_v\) is the number of input orbits over an occupied target, there are at most \(2R(v)(n_v-1)\le12(n_v-1)\) such ordered pairs there. Hence the first image uses at least \((p^3-O(p^{5/2}))/12\) fewer targets than its orbit count. Add the orbit-count upper bound for the second image. This proves the claimed joint deficit even before accounting for intersection of the two images. ∎

The obstruction to transferring the two-summand parabola example is visible in this calculation. A local quadratic test controls its ramifying pair. In a degree-two cover those are all the sheets. A three-summand moment map can have degree six, a second branch component, additional sheets above the first one, and several diagonals over the same component. The local square-class ambiguity itself survives unchanged.


## 5. Other proposed partners
### A degree-three cover and a degree-two cover

**Proposition 5.** Take the colored degree-three map of K and the degree-two map of the cancellation family with distinct \(\kappa_1,\kappa_2,\kappa_3\). No affine placement of either makes the two covers complementary. Their combined colored miss count is \(p^3/6+O(p^{5/2})\).

**Proof.** Use the explicit eliminations from the prior reports. For the quadratic family take \((t,t^2,t^3+\kappa_i t)\) in slots 1,2 and \((t,-t^2,t^3+\kappa_3t)\) in slot 3. Write \(q=Y-X^2,\ m=(\kappa_1-\kappa_2)/2,\ A=3q/2+(\kappa_1+\kappa_2)/2-\kappa_3,\ B=Z-X^3-\kappa_3X\). With \(u=t_1+t_2,\delta=t_1-t_2\) the fiber equations are \(\delta^2=(u-2X)^2+2q,\ Au+m\delta=B\). The field is generated by the square root of
\[
 D_E=(B-2AX)^2+2q(A^2-m^2).
\]
The second term is a product of three distinct linear factors in \(q\) up to a scalar, so \(D_E\) is geometrically irreducible. Its total-degree-six part is \(-X^6/2\).

For K, use the coordinates in the linked elimination with \(x=X/27,\ h=(810x^2-Y)/324\). The cubic is
\[
 A_K v^3+B_K v^2+(C_K-Z)v+hE_K=0 ,
\]
where \(A_K=2916x+216,\ B_K=30618x^2+4536x-5,\ C_K=107163x^3+22464x^2+x+540h,\ E_K=29160x^2+4320x+7-5832h\). Generically \(Z=A_Kv^2+B_Kv+C_K+hE_K/v\), a degree-three map. The three nonzero finite critical points are simple because their equation is \(2A_Kv^3+B_Kv^2-hE_K=0\), and \(hE_K\) varies nontrivially with \(h\). Their critical values are distinct, since two double preimages exceed the degree. The cubic therefore has geometric group \(S_3\) and its discriminant \(D_K\) has simple roots in \(Z\) over the generic \((x,h)\). Its \(Z^3\) coefficient is \(4A_K\), and where \(A_K=0\) the \(Z^2\) coefficient is \(B_K^2=(-173)^2\). Thus it has no content and is squarefree. In the original affine coordinates its highest homogeneous part is \(-3(774840978)^2x^{10}\). This follows by substituting the leading cubic coefficients \((2916x,30618x^2,107163x^3,36450x^4)\) in the cubic discriminant formula after inserting the expression for \(h\). K elimination and leading forms · [Quadratic elimination](../w1_review/README.md)

The odd affine divisors of these squarefree polynomials have different total degrees, ten and six, also after invertible affine transformations. Their quadratic fields stay distinct over the algebraic closure of the constants. The joint group is therefore \(S_3\times C_2\), by the unique quadratic subfield of an \(S_3\) splitting field. On the common étale open, missing both means a 3-cycle and a negative quadratic sign. Chebotarev gives \(1/3\cdot1/2\). In general an \(S_3\) cubic paired with its own sign field covers this open because a 3-cycle has **positive** sign. A nonsquare constant twist of that field misses the 3-cycles. The case of opposite twists for *two quadratic* maps is different. ∎

**Character filtering.** For the two signed moment curves in the memo, \(A\cap(-A)=\varnothing\) gives \(2|A|\le p-1\). The entire filtered union has at most \(p-1\) points and hence at most \(\binom{p+1}{3}\) unordered triples with repetition. Its miss fraction is at least \(5/6-O(1/p)\). Using the filtered pair as part of a larger union is a different problem.

### The elliptic quartic and its quadratic twist

**Proposition 6.** Let \(f\) be a monic separable cubic and \(E_e=\{(x,y,x^2):e y^2=f(x)\}\), \(e=1,\epsilon\), where \(\epsilon\) is a nonsquare. If \(p\equiv2\bmod3\), the *full union* misses at least \(c p^3-O(p^{5/2})\) for an absolute \(c>0\).

**Proof.** For each colored triple the map is finite over the algebraic closure. Give \(x_i,y_i\) weights 2,3. A common nonzero leading solution at infinity would satisfy \(\sum x_i=\sum x_i^2=\sum y_i=0,\ e_i y_i^2=x_i^3\). Over the algebraic closure the nonzero \(x\)-triple is proportional, in some order, to \((1,\omega,\omega^2)\), \(\omega\) a primitive cube root of unity. Its three cubes agree. This would give a signed sum of three elements of \(\{1,1/\sqrt\epsilon\}\) equal to zero. For pure types this fails for \(p>3\). For mixed types a cancellation requires \(\epsilon=4\) or \(1/4\), both squares. Thus there is no point at infinity. Equivalently the closure of the graph in the weighted projective compactification over the affine target has no boundary, and the affine morphism is proper, hence finite.

Use the cylinder \(3Z=X^2\) in target coordinates \((X,Y,Z)\). Over \(\mathbb F_p\), \(\sum x_i=X,\sum x_i^2=X^2/3\) forces all \(x_i=X/3\), by anisotropy of \(a^2+ab+b^2\). For fixed \(X\) these inputs give only boundedly many \(Y\)'s. We claim a dense open of the cylinder lies in the common étale locus. Fix generic \(X\) over the algebraic closure. The two constraints on the \(x_i\) give two lines through \((X/3,X/3,X/3)\), of directions \((1,\omega,\omega^2)\) and its conjugate. On each line the adjoining of the three square roots is generically étale. Every resulting curve component dominates the line, and \(Y=\sum y_i\) has a pole above its infinity since its leading coefficient cannot cancel by the signed-sum calculation. The degree is bounded, so the map to the \(Y\)-line is generically separable in large characteristic. Away from the crossing and the finitely many zeros of the \(y_i\), \(dX,dZ\) are independent. The nonzero differential of \(Y\) along the line cover gives rank three. Finiteness now proves the claim, since all points above a generic cylinder point have been accounted for.

There are \(p^2\) rational cylinder points, only \(O(p)\) representable there and \(O(p)\) in its intersection with the common bad locus. The last estimate is uniform by bounded-degree elimination and the claim. A rational missed point in this common étale locus supplies a simultaneous Frobenius derangement. The counting argument of §6 gives the asserted uniform positive density in the entire three-space. ∎

**Proposition 7. Any two of the four colored types miss a positive fraction, for every monic separable cubic \(f\) and every sufficiently large odd prime.** In particular the quadratic twist cannot supply two complementary branch covers, including when \(f\) has no rational root.

**Proof.** First find \(y\ne0\) such that both \(f(x)=y^2\) and \(f(u)=\epsilon y^2\) have rational roots. Translate the argument of \(f\) to write it as \(x^3+Ax+B\). If \(A\ne0\), each cover of the \(y\)-line given by \(f(x)=e y^2\) has geometric group \(S_3\). The source is geometrically irreducible since \(f/e\) is not a square, and the map has degree three. The two distinct simple critical points of \(f\) have distinct nonzero critical values (a zero critical value contradicts separability of \(f\)). At a square root of either critical value divided by \(e\), the quadratic base change is unramified and the cubic still has a simple transposition. Thus each \(y\)-image has size \(2p/3+O(\sqrt p)\), by Chebotarev, since four of the six permutations in \(S_3\) have a fixed letter. The two images have \(\ge p/3-O(\sqrt p)\) common values. If \(A=0\), then \(B\ne0\). When \(p\equiv2\bmod3\), cubing is bijective. When \(p\equiv1\bmod3\), the classes \(y^2-B,\epsilon y^2-B\) are independent modulo cubes, since they have disjoint simple zeros over the algebraic closure. The joint Kummer cover has geometric and arithmetic group \(C_3^2\), yielding \(p/9+O(\sqrt p)\) simultaneous cubes. This proves existence in all cases, uniformly. The chosen roots satisfy \(x\ne u\) since \(y\ne0\) and \(\epsilon\ne1\).

Use the shorthand \(P_\pm=(x,\pm y,x^2)\), \(Q_\pm=(u,\pm y,u^2)\). The equality \(P_++Q_-=P_-+Q_+\) is a collision between two colors. Add the same generic rational point \(L\) of the repeated color on both sides. The two triplets lie in different orbits of the repeated-slot swap since their singleton points differ. Both sum maps have full rank there. Indeed, the tangents of \(P_+,Q_-\) are independent by their distinct \(x\)-coordinates, as are those of \(P_-,Q_+\). A suitable \(L\) avoids both tangent planes. For a fixed normal, the tangent-plane condition on \(E_e\) is \(n_1+2x n_3+n_2 f'(x)/(2ey)=0\). It cannot hold identically, by the involution \(y\mapsto-y\), and its exceptional set has bounded size. The elliptic point estimate supplies \(L\).

As in §4, the smooth rational collision gives \(p^3-O(p^{5/2})\) ordered collisions outside the diagonal and swap graph. All fibers have size at most \(54\). The three curve equations have degrees three and the three sum equations have degrees \(1,1,2\) in the six plane coordinates, with finiteness proved above. The orbit-excess argument with \(2R(v)\le108\) shows that each mixed image has size at most \((1/2-1/108)p^3+O(p^{5/2})\). Here the input orbit count is \(p^3/2+O(p^{5/2})\) by the elliptic point estimate. A pure image has size at most \(p^3/6+O(p^{5/2})\). Adding any two of these bounds proves the assertion. The full four-type union on \(p\equiv1\bmod3\) remains open here. ∎

**Quartic right-hand sides.** The same two conclusions hold when \(f\) is any squarefree polynomial of degree four. The full union has positive miss density for \(p\equiv2\bmod3\), and any pair of its four types has positive joint miss density for all sufficiently large primes. The cubic results above also allow arbitrary nonzero leading coefficient \(a\), by the common coordinate change \((x,y,z)\mapsto(ax,ay,a^2z)\).

Here are the additional arguments for degree four. To bound a mixed image, it suffices to find a collision outside the swap graph that is étale at both triples. In the **repeated color** \(E_e\) find two distinct \(x,u\) giving the same nonzero \(y\), so that
\[
 (x,y,x^2)+(u,-y,u^2)=(x,-y,x^2)+(u,y,u^2).
\]
A common affine change on the embedded curves translates the polynomial argument to give \(f(x)=a x^4+b x^2+c x+d\). If \(c=0\), use \(u=-x\) and any rational point with \(xy\ne0\). If \(c\ne0\), the residual curve \((f(x)-f(u))/(x-u)=0\) is geometrically integral. In \(s=x+u,\ h=x-u\) its equation is \(h^2=-s^2-2b/a-2c/(as)\), with an odd pole at zero and no component at \(s=0\). On that curve \(f(x)/e\) has a simple zero at any pair of distinct roots \(x,u\) of \(f\) over the algebraic closure. The projection to \(x\) is étale at this pair since \(f'(u)\ne0\). Adjoining \(y^2=f(x)/e\) thus preserves geometric integrality. Lang–Weil supplies rational points with \(x\ne u,\ y\ne0\) for all large \(p\). Adding a generic rational singleton makes both sides étale by the tangent test in Proposition 7. The new collision is in different swap orbits because the two \(x\)'s differ and \(y\ne0\).

The resulting rational collision component dominates the target since both triples are étale there. Restrict it to the generic finite étale open, where the fiber bound is \(4^3\cdot2=128\) by Bézout. Removing the complement costs \(O(p^2)\) points on the component. The orbit-excess estimate now gives a fixed positive loss below \(p^3/2+O(p^{5/2})\) for each mixed type. The pure orbit counts finish the two-type assertion.

For the full union on \(p\equiv2\bmod3\), retain the cylinder \(3Z=X^2\) and the rational anisotropy argument from Proposition 6. We verify the good-target condition even though degree-four models can have boundary over finite targets. Work over the algebraic closure with \(h=X/3,\ (l_1,l_2,l_3)=(1,\omega,\omega^2)\), and \(x_i=h+l_i u+l_i^{-1}v,\ uv=q=(Z-X^2/3)/6\). At generic \(h\), on either axis \(q=0\), the three polynomials \(f(h+l_i u)\) (or their counterparts on the other axis) have disjoint simple zeros. Indeed, equality of two roots would give \((r-h)/l_i=(r'-h)/l_j\) for roots of \(f\), impossible at generic \(h\). Their square classes are independent over \(\overline{\mathbb F_p(h)}(u)\). Each axis cover is geometrically integral and \(Y=\sum y_i\) is nonconstant because independent sign changes would otherwise force each \(y_i\) constant on the curve. Separability and the rank check now follow as in Proposition 6.

To check infinity, write \(f(x)=a(x^2+Ax+B)^2+O(x)\) by matching its top three coefficients. On a branch at infinity,
\[
 y_i=k_i(x_i^2+Ax_i+B)+O(1/x_i),\qquad k_i=\pm\sqrt{a/e_i}.
\]
If any input escapes over the generic cylinder point, either \(u\) or \(v\) has a pole since \(h,q\) are integral. Suppose \(u\) has a pole and substitute \(v=q/u\). Interchanging \(l_i\) and \(l_i^{-1}\) treats the other case. For \(Y\) to stay finite, the coefficient \(\sum k_i l_i^2\) of \(u^2\) must vanish. Next \((2h+A)\sum k_i l_i\) must vanish modulo the valuation since the remaining terms are integral. Generic \(h\) forces \(\sum k_i l_i=0\). By the invertible three-point Fourier matrix all \(k_i\) coincide. In that case the expansion imposes the residue equation \(Y=k_1(Z+AX+3B)\), excluded at generic \(Y\) on the cylinder. This valuation test excludes boundary points over its generic point (a boundary specialization in the proper graph closure would provide such a valuation). Thus all fibers there are affine and finite, and the preceding rank calculation gives the required étale open. A good rational hole and the Frobenius count (2) finish the proof. For the four elliptic types the generic degree bound 128 gives, for instance, the absolute constant \((128!)^{-4}\) in that count.


## 6. What remains of the arbitrary-union theorem
**Exact finite criterion.** Take one ordered cover for each unordered color multiset \(I\), retaining the ordered parameter slots within that cover. Write \(N=\binom{m+2}{3}\), \(F=\mathbb F_p(X,Y,Z)\). All the maps are dominant and generically separable because the derivatives of each nonplanar bounded-degree curve span three-space, so three independently chosen tangent vectors have nonzero determinant generically. Let \(U\) be the common open where all these maps are finite étale with their generic degrees. Remove nonproper values as well as critical values. Let \(G\) and \(G_0\) be the arithmetic and geometric groups of the compositum of the normal closures, acting on the sheet sets \(\Omega_I\). Write \(\mathcal F\) for the Frobenius coset in \(G\). Then
\[
 \#(\mathbb F_p^3\setminus3\Gamma)
 =\frac{\#\{\sigma\in\mathcal F:\ \forall I,\ \Omega_I^\sigma=\varnothing\}}{|G_0|}p^3+O_m(p^{5/2}). \tag{2}
\]
In particular, **one rational missed point of \(U\)** proves the stated lower bound for that configuration with \(c(m)=(64!)^{-N}\). Conversely, if there is no joint derangement, every rational point of \(U\) is covered and the deficit is \(O_m(p^2)\).

**Proof.** A rational point of a finite étale fiber is a fixed sheet of its Frobenius permutation. The condition of having no fixed sheet on any of the covers is a union of conjugacy classes. Apply uniform Chebotarev on \(U\) to their disjoint union. The degrees are at most \(4^3=64\) by Bézout, hence \(G\) embeds in \((S_{64})^N\). For uniform complexity, one may construct \(U\) by taking the graph closures in projective source times affine target, removing the images of their boundaries and critical loci (or using the finite étale locus over the generic point). These operations, fiber products, open sheet-tuple loci and their components have complexity bounded in terms of the numbers and degrees of the defining equations. Thus the omitted closed set has \(O_m(p^2)\) points and the Chebotarev constant depends only on \(m\). This is also the bounded-complexity formulation in Entin's theorem. For a nonplanar polynomial curve of degree at most four, the parameter map is birational onto its image because its generic degree times the projective image degree is at most four and the latter is at least three. If one includes all rational points of the image curve, the finitely many extra singular or boundary points change the sumset on \(O_m(p^2)\) targets. Equivalently, remove their translated two-curve sum surfaces when choosing \(U\). ∎ [Entin, §4](https://arxiv.org/pdf/1805.05454)

**What inertia supplies.** Theorem F supplies an absolutely irreducible rational component of the *primitive critical divisor*. A contraction is a separate possibility before the bounded-multiplicity hypothesis is used. An absolutely irreducible rational surface has \(p^2+O(p^{3/2})\) rational points. If its image has dimension at most one, these lie over \(O(p)\) rational targets. Bounded parameter-to-point multiplicity gives \(\max R_3\gg p\), incompatible with fixed \(K\) for large enough \(p\). At an uncontracted simple component, generic separability on its surface image holds in bounded degree and large characteristic. At the generic point the Jacobian vanishes to order one, so the tame ramification index there is two (the order of the different is \(e-1\)). The geometric inertia group in a normal closure is cyclic in large characteristic. Its permutation can have several cycles, one for each ramified geometric point above the generic branch value, with lengths their indices. Nonproper sheets in a normalization and zeros of derivative speed factors must also be accounted for. Theorem F alone does not compute this whole permutation. [Reviewed Theorems C, D and F](../w1_review/README.md)

**Why pairwise divisor tests do not give (2).** Even finite étale covers on a common open can have a joint relation invisible to any pair of whole branch supports. Over \(XY\ne0\), take the three quadratic covers with square classes \(X,Y,XY\). The complete affine odd supports are distinct, and if the first two signs are negative the third is positive. All rational points of the open are covered. These are illustrative field extensions. The unresolved issue is their analogue for **actual sums of nonplanar curves with bounded rational fibers**. In the quadratic subproblem linear algebra over \(\mathbb F_2\) gives an exact test. Negative signs on all fields are consistent precisely when every relation \(\prod_{i\in I}D_i=c g^2\) has \(\chi(c)=(-1)^{|I|}\). A rational-function class whose affine prime valuations are all even is constant times a square by unique factorization. Higher-degree covers also require the permutation on each sheet set. Theorem 4 exhibits why even an exact coincidence with an opposite local twist cannot decide that permutation.

More specifically, for a geometrically \(S_3\) cubic and one geometrically connected quadratic cover, complementarity requires and suffices that the latter field equal the sign field **arithmetically**. Equality works because every cubic derangement is a 3-cycle. A different geometric quadratic field is disjoint from the splitting field, giving a miss fraction \(1/6+O(p^{-1/2})\). A different arithmetic field with the same geometric quadratic field is its nonsquare constant twist, giving \(1/3+O(p^{-1/2})\). This identifies the missing realization problem for that pair, without assuming that all competing joint actions reduce to pairs.

**An additional exclusion for partners of K, without a common-flag hypothesis.** Suppose \(-3\) is nonsquare. If one slot of a proposed polynomial partner has a leading direction outside the plane \(X=0\) in K's coordinates, its function field cannot contain the sign field of K. Indeed, such containment would make \(D_K(\sum \gamma_i)\) a square in the rational parameter field, hence a polynomial square over \(\mathbb F_p\) by unique factorization. Regard it as a polynomial in that slot's parameter \(t\), over the rational functions in the other two parameters. If its slot has degree \(d\) and leading \(X\)-coefficient \(a\ne0\), the degree-ten leading form in §5 gives leading coefficient \(-3(774840978)^2(a/27)^{10}\) in degree \(10d\). This is nonsquare even after adjoining independent variables. Thus any degree-two partner on these primes must have *all three* leading directions in that plane. This excludes candidates beyond linear images of K or the cancellation family. Aligned directions and other primes require additional arguments.

**An arbitrary-\(m\) subcase.** For translates of a single nonplanar polynomial cubic, the stated bound holds with \(c(m)=2^{-N}\). After a common affine change of coordinates the cubic is \(M(t)=(t,t^2,t^3)\), since its positive-degree coefficient vectors form a basis. Every colored sumset is then \(3M+h\) for a translation \(h\). By Newton's identities it requires complete splitting of the monic cubic recovered from the three power sums. Each translated discriminant is geometrically irreducible and squarefree, as seen from the depressed-cubic equation in §3. If two translated supports agree, their polynomials are proportional, and their common highest homogeneous part forces proportionality one. The \(r\le N\) distinct polynomials therefore have independent square classes over the algebraic closure of the constants, by their odd valuations. Their multiquadratic cover has full geometric group \((C_2)^r\). Prescribing all negative signs misses every type with density \(2^{-r}+O_m(p^{-1/2})\). This also shows why translations of a common cubic present a simpler union problem.

**Theorem 8. Arbitrarily many curves with a common parabolic projection.** Suppose that, in common affine target coordinates, the curves are \((t,t^2,f_i(t))\), with \(3\le\deg f_i\le d\) fixed. For \(p\equiv2\bmod3\) the full union misses \(c(m,d)p^3-O_{m,d}(p^{5/2})\). This includes nontranslate quartics, allows varying coefficients and needs no representation bound.

**Proof.** Use the cylinder \(3Y=X^2\). Rational points above it have all parameters equal to \(X/3\), giving only \(O_m(p)\) represented cylinder points. The issue is whether this cylinder is an excluded divisor at infinity in any cover. Fix a triple of polynomials, write \(h=X/3\), and over the quadratic constant extension let \((l_1,l_2,l_3)=(1,\omega,\omega^2)\). Set \(t_i=h+l_i u+l_i^{-1}v\). Then \(q=(Y-X^2/3)/6=uv\), and \(Z=\sum_i f_i(t_i)\).

Put \(k=\max\deg f_i\) for the triple, and \(c_i=[t^k]f_i\). On the \(u\)-axis, the coefficient of \(u^j\) is \(\sum_i l_i^j f_i^{(j)}(h)/j!\). Its coefficient of \(h^{k-j}\) is \(\binom kj\sum_i c_i l_i^j\). For \(j=k,k-1,k-2\) the three Fourier rows \((l_i^j)_i\) form an invertible matrix. At least one coefficient is nonzero. Thus the \(u\)-axis polynomial has degree \(M_+\ge k-2\ge1\) over the generic \(h\). The same holds for the \(v\)-axis, of degree \(M_-\). Reducing mixed monomials by \(uv=q\) produces pure exponents at most \(k-2\). Consequently the two highest exponents in the reduced form
\[
 Z=A_0(h,q)+\sum_{j=1}^{M_+}A_j(h,q)u^j+\sum_{j=1}^{M_-}B_j(h,q)v^j
\]
are still \(M_+,M_-\) and both leading coefficients are units at generic \(q=0\). Multiply the equation by \(u^{M_-}\) and eliminate every \(uv\) to obtain a polynomial in \(u\) with unit leading coefficient. Multiplication by \(v^{M_+}\) does the same for \(v\). Thus the sum map is finite on an open neighborhood of the generic cylinder point. On \(q=0\) its two axes carry nonconstant polynomials of degrees less than \(p\), hence are generically separable. Away from their intersection, \(q\) is a transverse parameter. This proves étaleness above the generic cylinder point. The argument descends from the quadratic extension.

Intersect these opens for all triples. At most \(O_{m,d}(p)\) rational cylinder points are removed, by bounded complexity, so a good rational hole exists. Apply (2), with \(d^3\) in place of 64. For \(d\le4\) the explicit constant in (2) applies. ∎

**Remaining obstruction.** For arbitrary nonplanar cubics and quartics one must exhibit a joint derangement in (2), or realize a fixed-point cover of the whole coset with admissible summand curves. The contraction estimate, one rational fold on each cover, and separate colored energy bounds leave this step open. Exact equality of complete branch supports is neither a uniqueness principle for the summands nor a necessary abstract condition for multiway covering. No genuinely complementary pair of admissible sums or counterexample to the arbitrary-union theorem is established here. In particular, the asymptotic miss density of the earlier union \(K_p\cup S K_p\), including its cross-flag triples, remains undetermined. The secant argument settles the full-domain everywhere-unramified polynomial search. Curves with rational speed zeros or punctured parameter domains require an independent smooth-collision argument. The explicit degree-nine punctured example has one.


## 7. Exact finite-field checks
Every entry below counts all targets. The nodal and Laurent rows use one ordered colored map. The blowdown and elliptic rows use the actual point-set union with all types. The branch-sharing and K/degree-two rows use exactly the two specified colored images. The exponents, labels and integer numerators are recorded in the output file. Here are representative runs.

| Case | \(p\) | Targets missed | Total targets | \(\sum R^2\) for a single colored map |
|---|---:|---:|---:|---:|
| Polynomial nodal cubic Gauss image | 23 | 4,449 | 12,167 | 24,277 |
| Polynomial nodal cubic Gauss image | 71 | 131,816 | 357,911 | 716,497 |
| Degree-nine Laurent, two poles | 61 | 87,721 | 226,981 | 422,082 |
| Degree-nine Laurent, two poles | 151 | 1,291,996 | 3,442,951 | 6,684,720 |
| Anisotropic blowdown, \(a=2\) | 71 | 92,470 | 357,911 | — |
| Identical branch support, weights \(221,113\) | 71 | 126,735 | 357,911 | — |
| Elliptic union, \(f=x^3-x,\epsilon=7\) | 71 | 98,461 | 357,911 | — |
| K and quadratic cancellation family, \(\kappa=(1,4,9)\) | 71 | 57,596 | 357,911 | — |

The code exhaustively checks zero rational determinants for each nodal example, the explicit Laurent collision, the mass of every counting histogram, and agreement of the four blowdown image types with the deduplicated union. An independent sign test checked every admissible \(a\) at seven primes from 13 through 41. None of its 110,990 certified targets counted across configurations had a representation. A separate elliptic test compared all six pairs of color types for 39 smooth model/prime choices, including split primes, 23 cubic models and 16 quartic models. The asymptotic conclusions above use proofs. Small-prime exceptional fibers of K can affect the numerical maxima. [Reproduction script](check.py) · [Main counts](checks.tsv) · [Blowdown sign certificates](sign_checks.tsv) · [Elliptic pair counts](elliptic_checks.tsv)



Use the same command with the argument `--signs` or `--elliptic` for the two additional checks.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 check.py
```
