module

public import TheoremL

@[expose] public section

namespace LogBound
open Filter Real Topology
open scoped Pointwise

/-- 強い予想（limsup r(n)/log n > 0）の否定の形: r(n)/log n → 0。 -/
theorem ratio_tendsto_zero : ∃ S : Set ℕ, 0 ∉ S ∧ (∀ᶠ n in atTop, n ∈ S + S) ∧
    Tendsto (fun n : ℕ ↦ (r S n : ℝ) / Real.log n) atTop (𝓝 0) := by
  obtain ⟨S, h0, hcov, C, hC, hb⟩ := theorem_L_positive
  refine ⟨S, h0, hcov, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hup : Tendsto (fun n : ℕ ↦ C / Real.log (Real.log (n:ℝ))) atTop (𝓝 0) :=
    hloglog.const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [hb, hlog.eventually_gt_atTop 0] with n hn hpos
    rw [div_le_iff₀ hpos]
    calc (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := hn
      _ = C / Real.log (Real.log n) * Real.log n := by ring

#print axioms ratio_tendsto_zero
end LogBound
