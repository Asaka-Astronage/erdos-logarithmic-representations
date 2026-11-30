module

public import Mean

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETMean

variable [ETMean.Windows]

lemma good_sub {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G) :
    good (fun k t ↦ F k t - G k t) := by
  simpa [sub_eq_add_neg] using good_add hf (good_mul (good_const (-1)) hg)

lemma mean_sub {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G) :
    mean (fun k t ↦ F k t - G k t) = mean F - mean G := by
  have hn := mean_smul (-1) hg
  simpa [sub_eq_add_neg] using (mean_add hf (good_mul (good_const (-1)) hg)).trans
    (congrArg (fun a ↦ mean F + a) hn)

lemma good_sq {F : ℕ → ℝ → ℝ} (hf : good F) : good (fun k t ↦ F k t ^ 2) := by
  simpa only [sq] using good_mul hf hf

lemma mean_nonneg {F : ℕ → ℝ → ℝ} (hf : good F)
    (h : ∀ᶠ k in atTop, ∀ t ∈ cell k, 0 ≤ F k t) : 0 ≤ mean F := by
  simpa only [mean_const] using mean_mono (good_const 0) hf h

lemma mean_variance {F : ℕ → ℝ → ℝ} (hf : good F) (u : ℝ) :
    mean (fun k t ↦ (F k t-u)^2) =
      mean (fun k t ↦ F k t^2) - 2*u*mean F + u^2 := by
  have h := mean_add (good_sub (good_sq hf) (good_mul (good_const (2*u)) hf)) (good_const (u^2))
  have hs := mean_sub (good_sq hf) (good_mul (good_const (2*u)) hf)
  rw [hs,mean_smul _ hf,mean_const] at h
  convert h using 2
  funext k t
  ring

lemma mean_sq_ge {F : ℕ → ℝ → ℝ} (hf : good F) :
    mean F ^ 2 ≤ mean (fun k t ↦ F k t ^ 2) := by
  have h := mean_nonneg (good_sq (good_sub hf (good_const (mean F))))
    (.of_forall fun k t _ ↦ sq_nonneg (F k t - mean F))
  rw [mean_variance hf] at h
  nlinarith

lemma variance_gap {F : ℕ → ℝ → ℝ} (hf : good F)
    (h1 : ∀ᶠ k in atTop, ∀ t ∈ cell k, 1 ≤ F k t) :
    4*(mean (fun k t ↦ F k t^2) - mean F ^ 2) ≤
      mean (fun k t ↦ (F k t^2)^2) - mean (fun k t ↦ F k t^2)^2 := by
  let m := mean (fun k t ↦ F k t^2)
  let u := Real.sqrt m
  have hm : 1 ≤ m := by
    have := mean_mono (good_const 1) (good_sq hf) (h1.mono fun k hk t ht ↦
      (show (1:ℝ) ≤ F k t^2 by nlinarith [hk t ht,sq_nonneg (F k t-1)]))
    simpa only [mean_const] using this
  have hu2 : u^2=m := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ u := by
    have h0 : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (u-1),mul_nonneg (show 0 ≤ u+1 by linarith)
      (show 0 ≤ u+1 by linarith)]
  have mono := mean_mono (good_mul (good_const 4) (good_sq (good_sub hf (good_const u))))
    (good_sq (good_sub (good_sq hf) (good_const m))) (by
      filter_upwards [h1] with k hk t ht
      have hh : 4 ≤ (F k t + u)^2 := by nlinarith [sq_nonneg (F k t+u-2),hk t ht]
      have := mul_le_mul_of_nonneg_right hh (sq_nonneg (F k t-u))
      change 4*(F k t-u)^2 ≤ (F k t^2-m)^2
      rw [← hu2]
      nlinarith only [this])
  rw [mean_smul _ (good_sq (good_sub hf (good_const u))),mean_variance hf,mean_variance (good_sq hf)] at mono
  change 4*(m-2*u*mean F+u^2) ≤ _ - 2*m*m +m^2 at mono
  change 4*(m-mean F^2) ≤ _-m^2
  nlinarith only [mono,sq_nonneg (u-mean F)]

lemma mean_deriv_zero {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G)
    (hd : ∀ k t, HasDerivAt (F k) (G k t) t) : mean G = 0 := by
  obtain ⟨B,hB⟩ := hf.2
  have hi (k : ℕ) : ave G k = (F k (topT k) - F k (botT k)) / lenT k := by
    rw [ave,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd k t) (intg hg k)]
  have ht := len_atTop
  have h0 : Tendsto (fun k ↦ (2*B)/lenT k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have ha : Tendsto (ave G) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (.of_forall fun k ↦ abs_nonneg _ ) _ h0
    filter_upwards [hB] with k hk
    rw [hi,abs_div,abs_of_pos (pos_len k)]
    apply div_le_div_of_nonneg_right _ (pos_len k).le
    have hl := hk (botT k) ⟨le_rfl,endpoints k⟩
    have hr := hk (topT k) ⟨endpoints k,le_rfl⟩
    linarith [abs_sub (F k (topT k)) (F k (botT k))]
  exact tendsto_nhds_unique (mean_spec hg) (ha.mono_left (Ultrafilter.of_le atTop))

end ETMean
