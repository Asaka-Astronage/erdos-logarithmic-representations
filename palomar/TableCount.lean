module

public import Counting

@[expose] public section

namespace LogBound

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Arithmetic mean of a finite list of contributions, indexed by the choices. -/
def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : I → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Raw exception count on the space of full tables. A row may encode a whole subtree. -/
theorem table_tail (Y : (i : I) → Ω i → ℝ) {b t z : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (h0 : ∀ i a, 0 ≤ Y i a) (h1 : ∀ i a, Y i a ≤ b) :
    ((univ.filter (fun f : (i : I) → Ω i ↦ z ≤ ∑ i, Y i (f i))).card : ℝ) ≤
      Fintype.card ((i : I) → Ω i) * Real.exp
        (((Real.exp t - 1) * ∑ i, mean (Y i) - t*z)/b) := by
  classical
  let w (i : I) (_ : Ω i) : ℝ := (Fintype.card (Ω i) : ℝ)⁻¹
  let X (i : I) (a : Ω i) : ℝ := Y i a / b
  have hw (i : I) : ∑ a, w i a = 1 := by
    simp [w, ne_of_gt (Fintype.card_pos (α := Ω i))]
  have h := LogBoundCore.product_tail w X (fun _ _ ↦ by dsimp [w]; positivity) hw
    (fun i a ↦ div_nonneg (h0 i a) hb.le)
    (fun i a ↦ (div_le_one hb).mpr (h1 i a)) (z := z/b) ht
  have hprod (f : (i : I) → Ω i) : ∏ i, w i (f i) = (Fintype.card ((i : I) → Ω i) : ℝ)⁻¹ := by
    simp [w, Fintype.card_pi, Nat.cast_prod]
  have hmean (i : I) : ∑ a, w i a * X i a = mean (Y i) / b := by
    simp only [w, X, ← Finset.mul_sum, ← Finset.sum_div, mean]
    ring
  simp_rw [hprod, hmean] at h
  simp only [X, ← Finset.sum_div, div_le_div_iff_of_pos_right hb] at h
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h
  have hcard : 0 < (Fintype.card ((i : I) → Ω i) : ℝ) := by positivity
  rw [div_le_iff₀ hcard] at h
  convert h using 1
  ring_nf

/-- Select one table for all targets, under a numerical budget uniform in the target. -/
theorem choose_table {V : Type*} [Fintype V]
    (Y : V → (i : I) → Ω i → ℝ) {b t z μ : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (h0 : ∀ v i a, 0 ≤ Y v i a) (h1 : ∀ v i a, Y v i a ≤ b)
    (hmean : ∀ v, ∑ i, mean (Y v i) ≤ μ)
    (budget : Fintype.card V * Real.exp (((Real.exp t - 1)*μ - t*z)/b) < 1) :
    ∃ f : (i : I) → Ω i, ∀ v, (∑ i, Y v i (f i)) < z := by
  classical
  let bad (v : V) := univ.filter (fun f : (i : I) → Ω i ↦ z ≤ ∑ i, Y v i (f i))
  have estimate (v : V) : ((bad v).card : ℝ) ≤
      Fintype.card ((i : I) → Ω i) * Real.exp (((Real.exp t - 1)*μ-t*z)/b) := by
    apply (table_tail (Y v) hb ht (h0 v) (h1 v)).trans
    gcongr
    · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
    · exact hmean v
  have total : ∑ v, (bad v).card < Fintype.card ((i : I) → Ω i) := by
    have H := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ estimate v)
    simp only [sum_const, card_univ, nsmul_eq_mul] at H
    have hc : 0 < (Fintype.card ((i : I) → Ω i) : ℝ) := by positivity
    have HH := mul_lt_mul_of_pos_right budget hc
    have totalR : (∑ v, ((bad v).card : ℝ)) < (Fintype.card ((i : I) → Ω i) : ℝ) :=
      H.trans_lt (by simpa only [one_mul, mul_left_comm, mul_assoc, mul_comm] using HH)
    exact_mod_cast totalR
  obtain ⟨f,hf⟩ := exists_outside_bad univ bad total
  exact ⟨f, fun v ↦ lt_of_not_ge (fun h ↦ hf v (mem_univ _) (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

#print axioms table_tail
#print axioms choose_table
end
end LogBound
