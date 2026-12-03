import Mathlib

open scoped BigOperators

namespace TowerEnergy

/-- Bounding a symmetric nonnegative Gram form by its largest row sum. -/
theorem gram_row_bound {I : Type*} [Fintype I]
    (G : I → I → ℝ) (a : I → ℝ) (S : ℝ)
    (nonneg : ∀ i j, 0 ≤ G i j) (sym : ∀ i j, G i j = G j i)
    (row : ∀ i, (∑ j, G i j) ≤ S) :
    (∑ i, ∑ j, G i j * (a i * a j)) ≤ S * ∑ i, (a i)^2 := by
  classical
  have h : (∑ i, ∑ j, (G i j * (a i * a j) + G i j * (a i * a j)))
      ≤ ∑ i, ∑ j, ((a i)^2 * G i j + (a j)^2 * G j i) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [← sym i j]
    nlinarith [mul_nonneg (nonneg i j) (sq_nonneg (a i - a j))]
  simp only [Finset.sum_add_distrib] at h
  have commute : (∑ i, ∑ j, (a j)^2 * G j i) = ∑ j, ∑ i, (a j)^2 * G j i :=
    Finset.sum_comm
  rw [commute] at h
  have hrow : (∑ i, ∑ j, (a i)^2 * G i j) ≤ S * ∑ i, (a i)^2 := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)).trans_eq (mul_comm _ _))
  linarith

/-- The dual frame estimate used in (2), on finite spaces with counting measure. -/
theorem dual_estimate {I X : Type*} [Fintype I] [Fintype X]
    (v : I → X → ℝ) (F : X → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (synthesis : ∀ a : I → ℝ,
      (∑ x, (∑ i, a i * v i x) ^ 2) ≤ S * ∑ i, (a i)^2) :
    (∑ i, (∑ x, F x * v i x) ^ 2) ≤ S * ∑ x, (F x)^2 := by
  classical
  let a : I → ℝ := fun i => ∑ x, F x * v i x
  let b : X → ℝ := fun x => ∑ i, a i * v i x
  change (∑ i, (a i)^2) ≤ _
  have link : (∑ x, F x * b x) = ∑ i, (a i)^2 := by
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ x, F x * (a i * v i x)) = ∑ x, a i * (F x * v i x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a i ^ 2 := by rw [← Finset.mul_sum, pow_two]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F b
  rw [link] at hc
  have hE : 0 ≤ ∑ x, (F x)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hA : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : (∑ x, (b x)^2) ≤ S * ∑ i, (a i)^2 := synthesis a
  have h := hc.trans (mul_le_mul_of_nonneg_left hb hE)
  by_cases hz : (∑ i, (a i)^2) = 0
  · rw [hz]
    exact mul_nonneg hS hE
  · have hp := lt_of_le_of_ne hA (Ne.symm hz)
    exact le_of_not_gt (fun hbad => by nlinarith [mul_pos hp (sub_pos.mpr hbad)])

/-- The finite counting-measure Bessel bound used for the normalized kernels. -/
theorem bessel_of_row_bound {I X : Type*} [Fintype I] [Fintype X]
    (v : I → X → ℝ) (F : X → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (positive : ∀ i x, 0 ≤ v i x)
    (row : ∀ i, (∑ j, ∑ x, v i x * v j x) ≤ S) :
    (∑ i, (∑ x, F x * v i x) ^ 2) ≤ S * ∑ x, (F x)^2 := by
  classical
  apply dual_estimate v F S hS
  intro a
  let G := fun i j => ∑ x, v i x * v j x
  have hg : ∀ i j, 0 ≤ G i j := fun i j =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (positive i x) (positive j x))
  have hs : ∀ i j, G i j = G j i := fun i j =>
    Finset.sum_congr rfl (fun x _ => mul_comm (v i x) (v j x))
  apply le_trans _ (gram_row_bound G a S hg hs row)
  apply le_of_eq
  simp only [G, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Permuting the second and fourth entries identifies difference and sum energy. -/
structure Quad (C : Type*) where
  first : C
  second : C
  third : C
  fourth : C

def energy_equiv {C G : Type*} [AddCommGroup G] (f : C → G) :
    {t : Quad C // f t.first - f t.second = f t.third - f t.fourth}
      ≃ {t : Quad C // f t.first + f t.second = f t.third + f t.fourth} where
  toFun t := ⟨⟨t.val.first, t.val.fourth, t.val.third, t.val.second⟩,
    sub_eq_sub_iff_add_eq_add.mp t.property⟩
  invFun t := ⟨⟨t.val.first, t.val.fourth, t.val.third, t.val.second⟩,
    sub_eq_sub_iff_add_eq_add.mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms energy_equiv
#print axioms bessel_of_row_bound
#print axioms gram_row_bound
#print axioms dual_estimate

end TowerEnergy
