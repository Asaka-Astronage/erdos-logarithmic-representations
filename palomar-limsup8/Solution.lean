module

public import LogDensity

@[expose] public section
namespace ET8
open Filter

/-- Ordered representations of `n` as a sum from `A`. A diagonal pair counts once. -/
noncomputable def r (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.HasAntidiagonal.antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card

/-- The reciprocal sum over positive integers up to `x` having at least eight
ordered representations, divided by the natural logarithm of `x`. -/
noncomputable def logRatioEight (A : Set ℕ) (x : ℕ) : ℝ :=
  (∑ i ∈ Finset.range x, (if 8 ≤ r A (i + 1) then (1 : ℝ) else 0) / ((i : ℝ) + 1)) /
    Real.log x

/-- The independent statement and the development count exactly the same pairs. -/
theorem r_eq (A : Set ℕ) (n : ℕ) : r A n = ET749.r A n := rfl

private theorem ratio_eq (A : Set ℕ) :
    logRatioEight A = ETDensity.logRatio (ETDensity.exceptional A) := by
  funext x
  classical
  simp only [logRatioEight, ETDensity.logRatio, ETDensity.harmonicMass, ET749.ind,
    ETDensity.exceptional, Set.mem_ofPred_eq, r_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 8 ≤ ET749.r A (i + 1) <;> simp [h]

theorem arbitrarily_large_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ∀ N : ℕ, ∃ n ≥ N, 8 ≤ r A n := by
  exact arbitrarily_large_eight_core A hA

theorem positive_lower_density_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hK : ∃ K : ℕ, ∀ n, r A n ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ * (x : ℝ) ≤ (((Finset.range (x + 1)).filter (fun n ↦ 8 ≤ r A n)).card : ℝ) := by
  exact positive_lower_density_eight_core A hA hK

theorem lower_log_density_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n : ℝ) ≤ K) :
    2 * (134 / 125 - (8 - 4 * Real.sqrt 3)) / ((K - 2) * (K - 6)) ≤
      liminf (logRatioEight A) atTop := by
  rw [ratio_eq]
  exact lower_log_density_eight_core A hA hK₀ hK

theorem lower_log_density_eight_cap_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hK : ∀ n, r A n ≤ 8) :
    (1 : ℝ) / 30000 < liminf (logRatioEight A) atTop := by
  rw [ratio_eq]
  have hb : ∀ n, (ET749.r A n : ℝ) ≤ 8 := fun n ↦ by exact_mod_cast hK n
  simpa only [show (2500 : ℝ) * ((8 - 2) * (8 - 6)) = 30000 by norm_num] using
    lower_log_density_eight_gt A hA (K := 8) (by norm_num) hb

end ET8

#print axioms ET8.r
#print axioms ET8.r_eq
#print axioms ET8.logRatioEight
#print axioms ET8.arbitrarily_large_eight
#print axioms ET8.positive_lower_density_eight
#print axioms ET8.lower_log_density_eight
#print axioms ET8.lower_log_density_eight_cap_eight
