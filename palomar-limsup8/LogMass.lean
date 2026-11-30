module

public import Density

@[expose] public section

open ET749 ETWave ETRadial ETEval ETFilter ETMean ETCap ETJets ETDensity Filter Set
open scoped Topology Pointwise
noncomputable section
namespace ETDensity
attribute [local fun_prop] rad_cont

def abelMass (E : Set ℕ) (t : ℝ) := avg (ind E) (rad t^2)

lemma abel_regular (E : Set ℕ) : regular (abelMass E) := by
  have hq (t : ℝ) : rad t^2 < 1 := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)
  have hcont : Continuous (fun t ↦ mass (ind E) (rad t^2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : ‖((rad t^2:ℝ):ℂ)‖ < 1 := by
      simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (rad t))] using hq t
    have hh : ContinuousAt (mass (ind E)) (rad t^2) := by
      simpa [Function.comp_def,gen_real] using Complex.continuous_re.continuousAt.comp
        ((gen_holo (bdd_ind E) hz).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact hh.comp (f := fun u : ℝ ↦ rad u^2) (rad_cont.pow 2).continuousAt
  refine ⟨(continuous_const.sub (rad_cont.pow 2)).mul hcont,1,.of_forall fun t ↦ ?_⟩
  have hn := mul_nonneg (sub_nonneg.mpr (hq t).le) (mass_nonneg (ind_nonneg E) (sq_nonneg (rad t)))
  rw [abs_of_nonneg (show 0 ≤ abelMass E t from hn)]
  apply avg_le (bdd_ind E) _ (sq_nonneg _) (hq t)
  intro n; unfold ind; split <;> norm_num

set_option linter.concreteInstances false
variable [Windows]

lemma scalar_level (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n:ℝ) ≤ K) :
    scalar (V A) ≤ 8*scalar (fun t ↦ X A t^2)-12 +
      (K-2)*(K-6)*scalar (abelMass (exceptional A)) := by
  let D := (K-2)*(K-6)
  let f (t : ℝ) := 8*X A t^2-12 + D*abelMass (exceptional A) t
  have hx := (regular_X A hK).sq
  have h₁ := ((regular.const 8).mul hx).sub (regular.const 12)
  have he := abel_regular (exceptional A)
  have h₂ := (regular.const D).mul he
  have hf : regular f := h₁.add h₂
  have hpre : Continuous (prefixError N K) := by
    unfold prefixError scale
    fun_prop (disch := exact rad_cont)
  have h := scalar_upper_error (regular_V A hK) hf hpre (prefixError_lim N K)
    (.of_forall fun t ↦ by
      dsimp only [f,D,abelMass]
      linarith only [upper_exceptional A hA hK₀ hK t])
  unfold f at h
  rwa [scalar_add h₁ h₂,scalar_sub ((regular.const 8).mul hx) (regular.const 12),
    scalar_const,scalar_mul 8 hx,scalar_mul D he] at h

lemma scalar_X_sq_lower (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) : 2 ≤ scalar (X A)^2 := by
  let c := scalar (X A)
  have hx := regular_X A hK
  have hc : 1 ≤ c := by simpa [c,scalar_const] using tail_mono (regular.const 1) hx (X_tail A hA hK)
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  by_contra! h
  change c^2 < 2 at h
  have hr : c < Real.sqrt 2 := (Real.lt_sqrt (by linarith)).mpr h
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  have hbs : b^2 < 2 := (Real.lt_sqrt (by linarith)).mp hb'
  have hh := tail_mono (regular.const b) hx (X_tail_below A hA hK hbs)
  rw [scalar_const] at hh
  exact (not_le.mpr hb) hh

lemma masked_scalar_lim (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) :
    Tendsto (fun H ↦ scalar (weightedEnergy A (mask H) 1)) atTop (𝓝 (scalar (X A))) := by
  have hx := regular_X A hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(K^2+1))
  have hd : 0<δ := div_pos hε (by positivity)
  have hδ : δ*K^2 ≤ ε/2 := by
    have he : δ*(2*(K^2+1))=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hd]
  have hlim : Tendsto (fun H : ℕ ↦ (4*δ)⁻¹*(H:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((4*δ)⁻¹))
  filter_upwards [hlim.eventually_lt_const (show 0<ε/2 by positivity)] with H hH
  have hw := regular_mask_X A H hK
  have hl := tail_mono (hx.sub hw) (regular.const (δ*K^2+(4*δ)⁻¹*(H:ℝ)⁻¹))
    (.of_forall fun t ↦ linear_loss A H hK t hd)
  rw [scalar_const,scalar_sub hx hw] at hl
  have hu := tail_mono hw hx (.of_forall fun t ↦ (energy_range A _ (mask_range H) 1 t).2.trans_eq (unfiltered_X A t))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

def logBound (K : ℝ) := 2*((134:ℝ)/125-capRatio)/((K-2)*(K-6))

/-- The finite certificate forces this lower bound on every moving logarithmic
mean of the exceptional Abel mass. -/
theorem mean_abel_lower (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n:ℝ) ≤ K) :
    logBound K ≤ scalar (abelMass (exceptional A)) := by
  let c := scalar (X A)
  let m := scalar (fun t ↦ X A t^2)
  let v := scalar (fun t ↦ (X A t^2)^2)
  let D := (K-2)*(K-6)
  let d := scalar (abelMass (exceptional A))
  have hx := regular_X A hK
  have hx1 := X_tail A hA hK
  have hc : 1 ≤ c := by simpa [c,scalar_const] using tail_mono (regular.const 1) hx hx1
  have hcm : c^2 ≤ m := mean_sq_ge hx.good
  have hv : 4*(m-c^2) ≤ v-m^2 := by
    apply variance_gap hx.good
    obtain ⟨a,ha⟩ := eventually_atTop.mp hx1
    filter_upwards [bot_atTop.eventually_ge_atTop a] with k hk t ht
    exact ha t (hk.trans ht.1)
  let w (H : ℕ) := scalar (weightedEnergy A (mask H) 1)
  have hw : Tendsto w atTop (𝓝 c) := masked_scalar_lim A hK
  have hC : (134:ℝ)/125*c^2 ≤ capRatio*c^2+D*d := by
    apply le_of_tendsto ((hw.pow 2).const_mul ((134:ℝ)/125))
    filter_upwards [hw.eventually_const_lt (show 0<c by linarith),eventually_gt_atTop 0] with H hpos hH
    let q := scalar (weightedEnergy A (mask H) 2)
    have hlow : (134:ℝ)/125*(w H)^2 ≤ q := by
      by_contra! hl
      exact ET8.profile_contradiction A hK H hpos hl
    have hV : scalar (V A) ≤ 8*m-12+D*d := scalar_level A hA hK₀ hK
    have hq : q ≤ scalar (V A)-v := filtered_mean A hH hK
    have hb := filtered_upper (q:=q-D*d) hcm (by linarith) hv
    change (134:ℝ)/125*(w H)^2 ≤ _
    linarith
  have h2 : 2 ≤ c^2 := scalar_X_sq_lower A hA hK
  apply (div_le_iff₀ (show 0<D from mul_pos (by linarith) (by linarith))).mpr
  change 2*((134:ℝ)/125-capRatio) ≤ d*D
  nlinarith only [hC,mul_nonneg (sub_nonneg.mpr capRatio_lt.le) (sub_nonneg.mpr h2)]

end ETDensity
