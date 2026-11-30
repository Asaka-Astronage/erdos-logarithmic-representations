module

public import LogCalculus

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETMean

variable [ETMean.Windows]

lemma bot_atTop : Tendsto botT atTop atTop :=
  tendsto_atTop_mono Windows.lower span_atTop

lemma good_tail {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ} (hb : ∀ t≥a, |f t|≤B) :
    good (fun _ t ↦ f t) := by
  refine ⟨fun _ ↦ hf.continuousOn,B,?_⟩
  filter_upwards [bot_atTop.eventually_ge_atTop a] with k hk t ht
  exact hb t (hk.trans ht.1)

lemma uniform_zero {F : ℕ → ℝ → ℝ} (hf : good F)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ t ∈ cell k, |F k t|≤e k) : mean F = 0 := by
  apply tendsto_nhds_unique (mean_spec hf)
  apply Filter.Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun k ↦ norm_nonneg _) (h.mono fun k hk ↦
    (Real.norm_eq_abs _).trans_le (ave_bound hf hk)) he

lemma shift_estimate {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (hb : ∀ t≥a, |f t|≤B) (k : ℕ) (d : ℝ) (hk : a+|d|≤botT k) :
    |ave (fun _ t ↦ f (t+d)) k - ave (fun _ t ↦ f t) k| ≤ 2*B*|d|/lenT k := by
  have short (x : ℝ) (hx : botT k ≤ x) :
      |∫ t in x..x+d, f t| ≤ B*|d| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=x+d) (C:=B)
      (f:=f) (by
        intro t ht
        rw [Real.norm_eq_abs]
        apply hb t
        have h1 : min x (x+d) < t := ht.1
        have h2 := neg_abs_le d
        cases le_total x (x+d) with
        | inl he => rw [min_eq_left he] at h1; linarith [abs_nonneg d]
        | inr he => rw [min_eq_right he] at h1; linarith)
    simpa [Real.norm_eq_abs] using h
  have a₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (botT k) (topT k))
    (hf.intervalIntegrable (μ:=volume) (topT k) (topT k+d))
  have a₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (botT k) (botT k+d))
    (hf.intervalIntegrable (μ:=volume) (botT k+d) (topT k+d))
  rw [ave,ave,← sub_div,abs_div,abs_of_pos (pos_len k),intervalIntegral.integral_comp_add_right]
  apply div_le_div_of_nonneg_right _ (pos_len k).le
  rw [show (∫ t in botT k+d..topT k+d, f t) - (∫ t in botT k..topT k, f t) =
    (∫ t in topT k..topT k+d, f t) - (∫ t in botT k..botT k+d, f t) by linarith only [a₁,a₂]]
  linarith only [abs_sub (∫ t in topT k..topT k+d, f t) (∫ t in botT k..botT k+d, f t),
    short (topT k) (endpoints k),short (botT k) le_rfl]

theorem shift_invariant {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ} (hb : ∀ t≥a, |f t|≤B) (d : ℝ) :
    mean (fun _ t ↦ f (t+d)) = mean (fun _ t ↦ f t) := by
  have hg := good_tail hf hb
  have hg' := good_tail (hf.comp (continuous_id.add continuous_const)) (a:=a-d) (fun t ht ↦
    hb (t+d) (by linarith))
  have h := (mean_spec hg').sub (mean_spec hg)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique h
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz : Tendsto (fun k ↦ 2*B*|d|/lenT k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop len_atTop
  apply squeeze_zero' (.of_forall fun k ↦ norm_nonneg _) _ hz
  filter_upwards [bot_atTop.eventually_ge_atTop (a+|d|)] with k hk
  exact (Real.norm_eq_abs _).trans_le (shift_estimate hf hb k d hk)

end ETMean
