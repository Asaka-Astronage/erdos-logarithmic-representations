module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup

/-!
# Eight ordered representations in an asymptotic basis of order two

The coverage hypothesis allows a finite initial interval of exceptions.
Both density statements assume a bound on the representation function.
-/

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

theorem arbitrarily_large_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ∀ N : ℕ, ∃ n ≥ N, 8 ≤ r A n := by
  sorry

theorem positive_lower_density_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hK : ∃ K : ℕ, ∀ n, r A n ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ * (x : ℝ) ≤ (((Finset.range (x + 1)).filter (fun n ↦ 8 ≤ r A n)).card : ℝ) := by
  sorry

theorem lower_log_density_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n : ℝ) ≤ K) :
    2 * (134 / 125 - (8 - 4 * Real.sqrt 3)) / ((K - 2) * (K - 6)) ≤
      liminf (logRatioEight A) atTop := by
  sorry

theorem lower_log_density_eight_cap_eight (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hK : ∀ n, r A n ≤ 8) :
    (1 : ℝ) / 30000 < liminf (logRatioEight A) atTop := by
  sorry

end ET8
