module

public import Thin

@[expose] public section
/-! 主任（Claude, 2026-11-29 22:5x JST）が LogBound の定義を使わずに書いた文面。
Erdős, Ann. NY Acad. Sci. 555 (1989), p.182, (10): 「A が薄い 2 次の基底（すべての n で A(n) < c√n）なら
limsup f(n)/log n = ∞」。ここでは A+A が有限個を除く全自然数を含むことを基底とし、
#{a ∈ A : a ≤ n} ≤ c√n（a < n で数える A(n) より強い条件）を薄さとし、f は順序付きの表現数（非順序の f は高々これ以下）。
limsup f/log n = ∞ ⇔ ∀ M, 無限に多くの n で M log n ≤ f(n)。その否定を示す。 -/
open Filter Real Finset
open scoped Pointwise

noncomputable def ordReps' (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((antidiagonal n).filter (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A)).card

noncomputable def cnt (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((range (n+1)).filter (fun a => a ∈ A)).card

theorem erdos_1989_10_false :
    ¬ (∀ A : Set ℕ, (A + A)ᶜ.Finite → (∃ c : ℝ, ∀ n : ℕ, (cnt A n : ℝ) ≤ c * Real.sqrt n) →
        ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M * Real.log n ≤ (ordReps' A n : ℝ)) := by
  classical
  intro H
  obtain ⟨S, -, hcov, ⟨c, -, hthin⟩, C, hC, hb⟩ := LogBound.theorem_L_thin
  have hfin : (S + S)ᶜ.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcov
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    by_contra h
    exact hn (hN n (not_lt.1 h))
  have hcnt : ∀ n, cnt S n = LogBound.countUpTo S n := by
    intro n; unfold cnt LogBound.countUpTo; rfl
  have hfreq := H S hfin ⟨c, fun n => by rw [hcnt]; exact hthin n⟩ 1
  have hr : ∀ n, (ordReps' S n : ℝ) = (LogBound.r S n : ℝ) := by
    intro n; unfold ordReps'; rw [LogBound.r_eq_orderedPairs]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hev : ∀ᶠ n : ℕ in atTop, (ordReps' S n : ℝ) < 1 * Real.log n := by
    filter_upwards [hb, hlog.eventually_gt_atTop 0, hloglog.eventually_gt_atTop C] with n hn hpos hll
    rw [hr]
    have hllpos : 0 < Real.log (Real.log n) := lt_trans hC hll
    calc (LogBound.r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := hn
      _ < Real.log (Real.log n) * Real.log n / Real.log (Real.log n) := by
          apply div_lt_div_of_pos_right _ hllpos
          exact mul_lt_mul_of_pos_right hll hpos
      _ = 1 * Real.log n := by field_simp
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

#print axioms erdos_1989_10_false
