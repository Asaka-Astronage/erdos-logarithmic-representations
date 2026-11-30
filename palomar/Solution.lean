module

public import Erdos10
public import StrongNeg

@[expose] public section
namespace ErdosLog
open Filter Topology
open scoped Pointwise

/-- Number of ordered pairs in `S × S` summing to `n`. A diagonal pair counts once. -/
noncomputable def r (S : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.HasAntidiagonal.antidiagonal n).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S)).card

/-- Number of elements of `S` in the closed interval from zero to `n`. -/
noncomputable def countUpTo (S : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.range (n + 1)).filter (fun a ↦ a ∈ S)).card

private theorem r_eq (S : Set ℕ) (n : ℕ) : r S n = LogBound.r S n := by
  classical
  exact (LogBound.r_eq_orderedPairs S n).symm

/-- Some positive basis has a pointwise upper bound at every sufficiently large integer. -/
theorem theorem_L_positive :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ᶠ n in atTop, n ∈ S + S) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  simpa only [r_eq] using LogBound.theorem_L_positive

/-- On a positive basis the ordered representation count divided by `log n` tends to zero. -/
theorem ratio_tendsto_zero :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ᶠ n in atTop, n ∈ S + S) ∧
      Tendsto (fun n : ℕ ↦ (r S n : ℝ) / Real.log n) atTop (𝓝 0) := by
  simpa only [r_eq] using LogBound.ratio_tendsto_zero

/-- One and the same basis satisfies the square-root counting bound and Theorem L. -/
theorem theorem_L_thin :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ᶠ n in atTop, n ∈ S + S) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (countUpTo S n : ℝ) ≤ c * Real.sqrt n) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  simpa only [r_eq, countUpTo, LogBound.countUpTo] using LogBound.theorem_L_thin

/-- Negation of Erdős's logarithmic conjecture (1989, p. 181, (2)). -/
theorem StrongNeg :
    ¬ (∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c * Real.log n ≤ (r A n : ℝ)) := by
  exact _root_.strong_conjecture_false

/-- Negation of the thin-basis assertion (1989, p. 182, (10)). -/
theorem erdos_1989_10_false :
    ¬ (∀ A : Set ℕ, (A + A)ᶜ.Finite →
      (∃ c : ℝ, ∀ n : ℕ, (countUpTo A n : ℝ) ≤ c * Real.sqrt n) →
      ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M * Real.log n ≤ (r A n : ℝ)) := by
  exact _root_.erdos_1989_10_false

end ErdosLog

#print axioms ErdosLog.r
#print axioms ErdosLog.countUpTo
#print axioms ErdosLog.theorem_L_positive
#print axioms ErdosLog.ratio_tendsto_zero
#print axioms ErdosLog.theorem_L_thin
#print axioms ErdosLog.StrongNeg
#print axioms ErdosLog.erdos_1989_10_false
