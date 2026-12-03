import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Unordered representations, including the diagonal. An unordered pair of
sum n is determined by its smaller member. -/
namespace ETLineOne

noncomputable def smallSummands (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (fun a => a ≤ n-a ∧ a ∈ A ∧ n-a ∈ A)

def BTwoTwo (A : Set ℕ) : Prop := ∀ n, (smallSummands A n).card ≤ 2

private theorem min_mem {A : Set ℕ} {a b n : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hs : a+b=n) :
    min a b ∈ smallSummands A n := by
  subst n
  classical
  rcases le_total a b with h | h
  · simp [smallSummands, h, ha, hb]
  · simp [smallSummands, h, ha, hb]

private theorem eq_of_three {S : Finset ℕ} (hs : S.card ≤ 2)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! hn
  exact (Nat.not_lt_of_ge hs) (Finset.two_lt_card_iff.mpr
    ⟨a, b, c, ha, hb, hc, hn.1, hn.2.1, hn.2.2⟩)

/-- Two triples with reversed positive gaps can coexist only at these
three offsets, including when the triples overlap. -/
theorem reflected_offsets {A : Set ℕ} (hA : BTwoTwo A) {x y p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (hx : x ∈ A) (hxp : x+p ∈ A) (hxpq : x+p+q ∈ A)
    (hy : y ∈ A) (hyq : y+q ∈ A) (hyqp : y+q+p ∈ A) :
    y+q = x ∨ y = x ∨ y = x+p := by
  let n := x+y+p+q
  have h₁ : min x (y+q+p) ∈ smallSummands A n :=
    min_mem hx hyqp (by dsimp [n]; omega)
  have h₂ : min (x+p) (y+q) ∈ smallSummands A n :=
    min_mem hxp hyq (by dsimp [n]; omega)
  have h₃ : min (x+p+q) y ∈ smallSummands A n :=
    min_mem hxpq hy (by dsimp [n]; omega)
  have h := eq_of_three (hA n) h₁ h₂ h₃
  omega

/-- The opposite orientation is forbidden even when the intervals touch at an endpoint. -/
theorem no_separated_reflection {A : Set ℕ} (hA : BTwoTwo A)
    {x y p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hxy : x+p+q ≤ y)
    (hx : x ∈ A) (hxp : x+p ∈ A) (hxpq : x+p+q ∈ A)
    (hy : y ∈ A) (hyq : y+q ∈ A) : y+q+p ∉ A := by
  intro h
  have := reflected_offsets hA hp hq hx hxp hxpq hy hyq h
  omega

def HasReflection (A : Set ℕ) : Prop :=
  ∃ x y p q : ℕ, 0 < p ∧ 0 < q ∧ x+p+q ≤ y ∧
    x ∈ A ∧ x+p ∈ A ∧ x+p+q ∈ A ∧ y ∈ A ∧ y+q ∈ A ∧ y+q+p ∈ A

private theorem three_in_order {S : Finset ℕ} (hS : 2 < S.card) :
    ∃ i j k, i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ i < j ∧ j < k := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hS
  have ord : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
      (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
  rcases ord with h | h | h | h | h | h
  · exact ⟨a,b,c,ha,hb,hc,h⟩
  · exact ⟨a,c,b,ha,hc,hb,h⟩
  · exact ⟨b,a,c,hb,ha,hc,h⟩
  · exact ⟨b,c,a,hb,hc,ha,h⟩
  · exact ⟨c,a,b,hc,ha,hb,h⟩
  · exact ⟨c,b,a,hc,hb,ha,h⟩

/-- Exact characterization (5), including a middle diagonal. -/
theorem bTwoTwo_iff_no_reflection (A : Set ℕ) :
    BTwoTwo A ↔ ¬HasReflection A := by
  classical
  constructor
  · rintro hA ⟨x,y,p,q,hp,hq,hxy,hx,hxp,hxpq,hy,hyq,hyqp⟩
    exact no_separated_reflection hA hp hq hxy hx hxp hxpq hy hyq hyqp
  · intro avoid n
    by_contra! bad
    obtain ⟨i,j,k,hi,hj,hk,hij,hjk⟩ := three_in_order bad
    simp only [smallSummands, Finset.mem_filter, Finset.mem_range] at hi hj hk
    have e₁ : i+(j-i) = j := by omega
    have e₂ : i+(j-i)+(k-j) = k := by omega
    have e₃ : (n-k)+(k-j) = n-j := by omega
    have e₄ : (n-k)+(k-j)+(j-i) = n-i := by omega
    apply avoid
    refine ⟨i, n-k, j-i, k-j, by omega, by omega, by omega,
      hi.2.2.1, ?_, ?_, hk.2.2.2, ?_, ?_⟩
    · simpa [e₁] using hj.2.2.1
    · simpa only [e₂] using hk.2.2.1
    · simpa only [e₃] using hj.2.2.2
    · simpa only [e₄] using hi.2.2.2

#print axioms bTwoTwo_iff_no_reflection
#print axioms reflected_offsets
#print axioms no_separated_reflection


/-- Two applications of Cauchy--Schwarz. A key h occurs in the cells J h,
and f h j counts its witnesses there. -/
theorem grouped_mass_bound {ι κ : Type*} (keys : Finset ι)
    (J : ι → Finset κ) (f : ι → κ → ℕ) (t : ℕ)
    (hs : ∀ h ∈ keys, (J h).card ≤ t) :
    (∑ h ∈ keys, ∑ j ∈ J h, f h j)^2 ≤
      keys.card * t * ∑ h ∈ keys, ∑ j ∈ J h, (f h j)^2 := by
  calc
    _ ≤ keys.card * ∑ h ∈ keys, (∑ j ∈ J h, f h j)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ keys.card * ∑ h ∈ keys, t * ∑ j ∈ J h, (f h j)^2 := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro h hh
      exact (sq_sum_le_card_mul_sum_sq (s := J h) (f := f h)).trans
        (Nat.mul_le_mul_right _ (hs h hh))
    _ = _ := by rw [← Finset.mul_sum, Nat.mul_assoc]

/-- The quantitative incidence step (3) of Theorem 1. P and G are the
unsuccessful and successful differences; membership in these two families
has already been accounted for in the mass and local-energy hypotheses. -/
theorem many_successful_differences {ι κ : Type*} (P G : Finset ι)
    (J : ι → Finset κ) (f : ι → κ → ℕ) (H R t M : ℕ)
    (hM : 0 < M) (hH : P.card ≤ H)
    (hp : ∀ h ∈ P, (J h).card ≤ t) (hg : ∀ h ∈ G, (J h).card ≤ R)
    (hsum : (∑ h ∈ P, ∑ j ∈ J h, f h j) +
      (∑ h ∈ G, ∑ j ∈ J h, f h j) = M)
    (he : (∑ h ∈ P, ∑ j ∈ J h, (f h j)^2) +
      (∑ h ∈ G, ∑ j ∈ J h, (f h j)^2) ≤ 3*M)
    (hlarge : 12*H*t ≤ M) : M ≤ 12*R*G.card := by
  let p := ∑ h ∈ P, ∑ j ∈ J h, f h j
  let g := ∑ h ∈ G, ∑ j ∈ J h, f h j
  have htotal : p + g = M := hsum
  have Pe : (∑ h ∈ P, ∑ j ∈ J h, (f h j)^2) ≤ 3*M := by omega
  have Ge : (∑ h ∈ G, ∑ j ∈ J h, (f h j)^2) ≤ 3*M := by omega
  have pBound : p^2 ≤ H*t*(3*M) :=
    (grouped_mass_bound P J f t hp).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hH) Pe)
  have gBound : g^2 ≤ G.card*R*(3*M) :=
    (grouped_mass_bound G J f R hg).trans (Nat.mul_le_mul_left _ Ge)
  have hp2 : (2*p)^2 ≤ M^2 := by
    nlinarith only [pBound, Nat.mul_le_mul_right M hlarge]
  have half : 2*p ≤ M := by
    by_contra! bad
    have := Nat.mul_self_lt_mul_self bad
    nlinarith only [hp2, this]
  have ceilHalf : M ≤ 2*g := by omega
  have final : M*M ≤ (12*R*G.card)*M := by
    nlinarith only [Nat.mul_self_le_mul_self ceilHalf, gBound]
  exact Nat.le_of_mul_le_mul_right final hM

#print axioms grouped_mass_bound
#print axioms many_successful_differences

end ETLineOne
