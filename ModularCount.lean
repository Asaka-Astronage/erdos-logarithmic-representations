module

public import Digits

@[expose] public section

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section
set_option maxRecDepth 6000

/-- Count the exponent-carry and correction choices before choosing the first summand. -/
theorem corrected_reps {A Z : Type*} [AddCommGroup A] [AddCommGroup Z]
    [DecidableEq A] [DecidableEq Z] (E : A ≃ Z) (H : Finset Z)
    (carry : ∀ x y, ∃ h ∈ H, E x + E y = E (x+y) + h)
    (D U : Finset A) (L R : Finset Z) {K : ℝ} (bound : ∀ v, (reps D U v : ℝ) ≤ K) (t : Z) :
    (reps (D.map E.toEmbedding - L) (U.map E.toEmbedding - R) t : ℝ) ≤
      (L.card*R.card*H.card : ℕ)*K := by
  classical
  let pins := L ×ˢ R ×ˢ H
  let part (b : Z × Z × Z) := (summands D U (E.symm (t+b.1+b.2.1-b.2.2))).image
    (fun x ↦ E x-b.1)
  let S := summands (D.map E.toEmbedding-L) (U.map E.toEmbedding-R) t
  have sub : S ⊆ pins.biUnion part := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_summands.mp ha
    obtain ⟨xl,hxl,l,hl,rfl⟩ := mem_sub.mp h1
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hxl
    obtain ⟨z,hz,r,hr,hzr⟩ := mem_sub.mp h2
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    change E y-r = t-(E x-l) at hzr
    obtain ⟨h,hh,hxy⟩ := carry x y
    have tar : E.symm (t+l+r-h) = x+y := by
      apply E.injective
      rw [Equiv.apply_symm_apply]
      linear_combination (norm := abel) hxy - hzr
    refine mem_biUnion.mpr ⟨(l,r,h),mem_product.mpr ⟨hl,mem_product.mpr ⟨hr,hh⟩⟩,
      mem_image.mpr ⟨x,mem_summands.mpr ⟨hx,?_⟩,rfl⟩⟩
    simpa [tar] using hy
  have each (b : Z × Z × Z) : ((part b).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr card_image_le).trans (bound _)
  have hn := (card_le_card sub).trans card_biUnion_le
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ∑ b ∈ pins, ((part b).card : ℝ) := by exact_mod_cast hn
    _ ≤ ∑ _b ∈ pins, K := sum_le_sum fun b _ ↦ each b
    _ = _ := by simp [pins,Nat.mul_assoc]

/-- A bounded representation function controls the size of a stage independently of D. -/
theorem size_from_self {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (U : Finset A) (H : ℕ) (h : ∀ v, reps U U v ≤ H) :
    U.card^2 ≤ Fintype.card A * H := by
  classical
  rw [pow_two, ← card_product, ← card_univ (α := A)]
  apply card_le_of_fibers (U ×ˢ U) univ (fun xy ↦ xy.1+xy.2) H (fun _ _ ↦ mem_univ _)
  intro z _
  apply le_trans _ (h z)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hm,hs⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_summands.mpr ⟨hx,by simpa [← hs] using hy⟩
  · rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab hxa
    obtain ⟨_,h1⟩ := mem_filter.mp hxy
    obtain ⟨_,h2⟩ := mem_filter.mp hab
    exact Prod.ext hxa (add_left_cancel (hxa ▸ h1.trans h2.symm))

theorem finite_size {p : ℕ} [Fact p.Prime] (U : Finset (Space p))
    (h : ∀ v, reps U U v ≤ 18^16) : U.card ≤ 18^8*p^16 := by
  have H := size_from_self U _ h
  rw [show Fintype.card (Space p) = p^32 from word_card p 16] at H
  have H' : U.card^2 ≤ (18^8*p^16)^2 := H.trans_eq (by ring)
  exact le_of_not_gt (fun hh ↦ (not_lt_of_ge H') (Nat.pow_lt_pow_left hh (by decide)))

#print axioms corrected_reps
#print axioms finite_size
end
end LogBound
