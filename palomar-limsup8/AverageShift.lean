module

public import CircleSwap
public import ScalarMean

@[expose] public section
open Filter Set MeasureTheory ET749 ETMean ETCircle
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETAvg

variable [ETMean.Windows]

lemma ave_abs {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) (C : ℝ)
    (h : ∀ t∈cell k, |f t-g t|≤C) :
    |ave (fun _ t ↦ f t) k-ave (fun _ t ↦ g t) k|≤C := by
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const (a:=botT k) (b:=topT k) (C:=C)
    (f:=fun t ↦ f t-g t) (fun t ht ↦ by
      simpa [Real.norm_eq_abs] using h t (Ioc_subset_Icc_self (by rwa [← uIoc_of_le (endpoints k)])))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    width k,abs_of_pos (pos_len k)] at hp
  rw [ave,ave,← sub_div,abs_div,abs_of_pos (pos_len _)]
  exact (div_le_iff₀ (pos_len k)).mpr hp

lemma uniform_shift {Y : Type*} (F : Y → ℝ → ℝ) (g : ℝ → ℝ) (hF : ∀ y, Continuous (F y))
    (hg : regular g) (u : ℝ) (d : Y → ℝ) {D : ℝ} (hd : ∀ y, |d y|≤D)
    (h : ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ y, |F y t-u*g (t+d y)|≤ε) :
    ∀ ε>0, ∀ᶠ k : ℕ in atTop, ∀ y,
      |ave (fun _ t ↦ F y t) k - u*ave (fun _ t ↦ g t) k|≤ε := by
  obtain ⟨B,hB⟩ := hg.2
  obtain ⟨a,ha⟩ := eventually_atTop.mp hB
  have hB₀ : 0≤B := (abs_nonneg _).trans (ha a le_rfl)
  intro ε hε
  obtain ⟨a',ha'⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
  have hs : Tendsto (fun k ↦ (|u| *2*B*D)/lenT k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop len_atTop
  filter_upwards [bot_atTop.eventually_ge_atTop a',bot_atTop.eventually_ge_atTop (a+D),
    hs.eventually_lt_const (show 0<ε/2 by positivity)] with k hk hk' hk'' y
  have h₁ := ave_abs (hF y) (continuous_const.mul (hg.1.comp (continuous_id.add continuous_const)))
    k (ε/2) (fun t ht ↦ ha' t (hk.trans ht.1) y)
  have e : ave (fun _ t ↦ u*g (t+d y)) k = u*ave (fun _ t ↦ g (t+d y)) k := by
    simp [ave,intervalIntegral.integral_const_mul,mul_div_assoc]
  change |ave (fun _ t ↦ F y t) k - ave (fun _ t ↦ u*g (t+d y)) k|≤_ at h₁
  rw [e] at h₁
  have h₂ := shift_estimate hg.1 ha k (d y) (by linarith [hd y])
  have h₃ : |u*ave (fun _ t ↦ g (t+d y)) k-u*ave (fun _ t ↦ g t) k|≤ε/2 := by
    rw [← mul_sub,abs_mul]
    calc _ ≤ |u| *(2*B*|d y|/lenT k) := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
         _ ≤ |u| *2*B*D/lenT k := by
           rw [← mul_div_assoc]
           apply div_le_div_of_nonneg_right _ (pos_len k).le
           nlinarith only [mul_le_mul_of_nonneg_left (hd y) (show 0 ≤ |u| *2*B by positivity)]
         _ ≤ _ := hk''.le
  linarith only [abs_sub_le (ave (fun _ t ↦ F y t) k) (u*ave (fun _ t ↦ g (t+d y)) k) (u*ave (fun _ t ↦ g t) k),h₁,h₃]

lemma ave_cont (F : C(ℝ×Torus,ℝ)) (k : ℕ) : Continuous (fun y ↦ ave (fun _ t ↦ F (t,y)) k) := by
  let I := ∫ t in botT k..topT k, F.curry t
  have he (y : Torus) : (∫ t in botT k..topT k, F (t,y)) = I y :=
    (ContinuousMap.evalCLM ℝ y).intervalIntegral_comp_comm (F.curry.continuous.intervalIntegrable _ _)
  simpa only [ave,he] using I.continuous.div_const (lenT k)

lemma circle_limit (F : C(ℝ×Torus,ℝ)) (g : ℝ → ℝ) (hg : regular g) (u : ℝ)
    (h : ∀ ε>0, ∀ᶠ k : ℕ in atTop, ∀ y,
      |ave (fun _ t ↦ F (t,y)) k-u*ave (fun _ t ↦ g t) k|≤ε) :
    Tendsto (fun k ↦ ∫ y, ave (fun _ t ↦ F (t,y)) k ∂haar) (↑UF : Filter ℕ) (𝓝 (u*scalar g)) := by
  have hz : Tendsto (fun k ↦ (∫ y, ave (fun _ t ↦ F (t,y)) k ∂haar)-u*ave (fun _ t ↦ g t) k)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε/2) (by positivity)] with k hk
    let c := u*ave (fun _ t ↦ g t) k
    have he := norm_integral_le_of_norm_le_const (μ:=haar) (f:=fun y ↦ ave (fun _ t ↦ F (t,y)) k-c)
      (C:=ε/2) (.of_forall fun y ↦ by simpa [Real.norm_eq_abs,c] using hk y)
    rw [integral_sub (f:=fun y ↦ ave (fun _ t ↦ F (t,y)) k) (g:=fun _ ↦ c)
      ((ave_cont F k).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)] at he
    simpa [Real.dist_eq,c] using lt_of_le_of_lt he (by simp; linarith)
  have ht := (hz.mono_left (Ultrafilter.of_le atTop)).add ((mean_spec hg.good).const_mul u)
  simpa [scalar,UF] using ht

end ETAvg
