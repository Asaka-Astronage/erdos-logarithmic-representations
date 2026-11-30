module

public import Filtered

@[expose] public section
open ET749 ETWave ETRadial ETEval ETProjection ETMean ETCircle ETFilter MeasureTheory Finset Filter Set
open scoped Topology
noncomputable section
namespace ETFilter
set_option maxHeartbeats 300000

lemma linear_loss (A : Set ℕ) (H : ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) (t : ℝ)
    {δ : ℝ} (hd : 0<δ) :
    X A t - weightedEnergy A (mask H) 1 t ≤ δ*K^2 + (4*δ)⁻¹*(H:ℝ)⁻¹ := by
  let Y (x : Torus) := scale (rad t) * ‖fval A t x‖^2
  let D (x : Torus) := ‖detect H x‖^2
  have hY : Continuous Y := continuous_const.mul (((cont_fval A).comp (continuous_const.prodMk continuous_id)).norm.pow 2)
  have hD : Continuous D := (detect H).continuous.norm.pow 2
  have h (x : Torus) : D x * Y x ≤ δ*Y x^2+(4*δ)⁻¹*D x := by
    have h₀ : 0≤D x := sq_nonneg _
    have h₁ : D x≤1 := pow_le_one₀ (norm_nonneg _) (det_norm_le H x)
    have hs := sq_nonneg (2*δ*Y x-D x)
    have hD2 := mul_nonneg h₀ (sub_nonneg.mpr h₁)
    apply (le_of_mul_le_mul_left (a:=4*δ) _ (by positivity))
    field_simp
    nlinarith only [hs,hD2]
  have cint {f : Torus → ℝ} (hf : Continuous f) : Integrable f haar :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh := integral_mono (cint (hD.mul hY))
    (cint ((continuous_const.mul (hY.pow 2)).add (continuous_const.mul hD))) h
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at hh
  rw [integral_add (cint (continuous_const.mul (hY.pow 2)) : Integrable (fun x ↦ δ*Y x^2) haar) (cint (continuous_const.mul hD) : Integrable (fun x ↦ (4*δ)⁻¹*D x) haar),
    integral_const_mul,integral_const_mul] at hh
  have heD : (∫ x, D x ∂haar) = (H:ℝ)⁻¹ := det_energy H
  rw [heD] at hh
  have hV : (∫ x, Y x^2 ∂haar) = V A t := by
    rw [← unfiltered_V A hK]
    simp [Y,weightedEnergy,ang,integrand,mul_pow,← pow_mul,integral_const_mul]
  rw [hV] at hh
  have he (x : Torus) : D x * Y x = scale (rad t)*(D x*‖fval A t x‖^2) := by dsimp [Y]; ring
  simp only [he,integral_const_mul] at hh
  rw [subtract_mask,unfiltered_X,pow_one,Nat.mul_one]
  dsimp [D] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (V_bd A hK t).2 hd.le]

lemma det_lim {H : ℕ} (hH : 0<H) : Tendsto (fun t ↦ detR H (rad t)) atTop (𝓝 1) := by
  have h : Continuous (detR H) := by unfold detR; fun_prop
  have e : detR H 1=1 := by simp [detR,(Nat.cast_pos (α:=ℝ)).mpr hH |>.ne']
  simpa only [e,Function.comp_def] using h.continuousAt.tendsto.comp rad_lim

end ETFilter
