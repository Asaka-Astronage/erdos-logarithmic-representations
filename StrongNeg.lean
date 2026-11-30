module

public import Corollary

@[expose] public section
/-! Claude formulated the negation of the logarithmic conjecture with an independent
ordered-pair count. The conjecture would require a positive multiple of `log n`
to be reached infinitely often for every set whose sumset is cofinite. -/
open Filter Real Topology Finset
open scoped Pointwise

noncomputable def ordReps (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((antidiagonal n).filter (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A)).card

theorem strong_conjecture_false :
    ¬ (∀ A : Set ℕ, (A + A)ᶜ.Finite →
        ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c * Real.log n ≤ (ordReps A n : ℝ)) := by
  classical
  intro H
  obtain ⟨S, -, hcov, htend⟩ := LogBound.ratio_tendsto_zero
  have hfin : (S + S)ᶜ.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcov
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    by_contra h
    exact hn (hN n (not_lt.1 h))
  obtain ⟨c, hc, hfreq⟩ := H S hfin
  have hr : ∀ n, (ordReps S n : ℝ) = (LogBound.r S n : ℝ) := by
    intro n
    unfold ordReps
    rw [LogBound.r_eq_orderedPairs]
  have hev : ∀ᶠ n : ℕ in atTop, (LogBound.r S n : ℝ) / Real.log n < c :=
    htend (gt_mem_nhds hc)
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, c * Real.log n ≤ (ordReps S n : ℝ) ∧
      (LogBound.r S n : ℝ) / Real.log n < c ∧ 0 < Real.log (n:ℝ) := by
    obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually (hev.and hlog)).exists
    exact ⟨n, h1, h2.1, h2.2⟩
  rw [hr, ← le_div_iff₀ hn3] at hn1
  linarith

#print axioms strong_conjecture_false
