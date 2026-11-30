module

public import ScalarMean
public import Filtered

@[expose] public section
open ET749 ETWave ETRadial ETFilter ETMean ETCircle Filter MeasureTheory Set
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETProfile

def pref (t : ℝ) := Real.exp (-t/4)
def rawEnergy (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) (t : ℝ) :=
  pref t^(2*m) * ang W (integrand A m) t
def correction (t : ℝ) := rate t/(1-rad t^2)

lemma correction_pos (t : ℝ) : 0<correction t := div_pos (Real.exp_pos _)
  (sub_pos.mpr (pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)))

lemma correction_lim : Tendsto correction atTop (𝓝 1) := by
  have h (t : ℝ) : 1  ≤  correction t ∧ correction t  ≤  1+rate t := by
    let s := rate t
    have hs : 0<s := Real.exp_pos _
    have hd : 0<1-Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h₁ := Real.add_one_le_exp (-s)
    have h₂ := Real.add_one_le_exp s
    have h₃ : (1+s)*Real.exp (-s)  ≤  1 := by
      rw [Real.exp_neg]
      exact_mod_cast (show (1+s)*(Real.exp s)⁻¹ ≤ 1 by rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]; linarith)
    unfold correction
    rw [rad_sq]
    change 1 ≤ s/(1-Real.exp (-s)) ∧ s/(1-Real.exp (-s)) ≤ 1+s
    constructor
    · apply (le_div_iff₀ hd).mpr; linarith
    · apply (div_le_iff₀ hd).mpr; nlinarith only [h₃]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add rate_lim) (fun t ↦ (h t).1) (fun t ↦ (h t).2)

lemma pref_four (t : ℝ) : pref t^4 = rate t := by
  rw [pref,← Real.exp_natCast_mul]; unfold rate; congr 1; push_cast; ring

lemma scale_pref (t : ℝ) : (correction t).sqrt * scale (rad t) = pref t^2 := by
  have hp : 0  ≤  pref t := (Real.exp_pos _).le
  have hs : 0 ≤ scale (rad t) := Real.sqrt_nonneg _
  have hc := Real.sq_sqrt (correction_pos t).le
  have h := scale_sq (rad_pos t).le (rad_lt t)
  have hn : 0<1-rad t^2 := sub_pos.mpr (pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide))
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hs) (sq_nonneg _)).mp
  rw [mul_pow,hc,h,← pow_mul,pref_four]
  exact div_mul_cancel₀ _ hn.ne'

lemma raw_eq (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) (t : ℝ) :
    rawEnergy A W m t = (correction t).sqrt^m * weightedEnergy A W m t := by
  rw [rawEnergy,weightedEnergy,pow_mul,← scale_pref,mul_pow,mul_assoc]

lemma cont_raw (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) : Continuous (rawEnergy A W m) := by
  unfold rawEnergy pref
  apply Continuous.mul _ (cont_ang ..)
  fun_prop

lemma raw_regular {A : Set ℕ} {W : C(Torus,ℝ)} {m : ℕ} (h : regular (weightedEnergy A W m)) :
    regular (rawEnergy A W m) := by
  have hc : Continuous correction := by
    unfold correction rate
    apply (Real.continuous_exp.comp continuous_id.neg).div (continuous_const.sub (rad_cont.pow 2))
    intro t; exact (sub_pos.mpr (pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide : 2≠0))).ne'
  have hi := regular.of_limit (hc.sqrt.pow m) (Real.continuous_sqrt.continuousAt.tendsto.comp correction_lim |>.pow m)
  simpa only [funext (raw_eq A W m),Pi.pow_apply,Function.comp_apply] using hi.mul h

variable [ETMean.Windows]

lemma raw_mean {A : Set ℕ} {W : C(Torus,ℝ)} {m : ℕ} (h : regular (weightedEnergy A W m)) :
    scalar (rawEnergy A W m) = scalar (weightedEnergy A W m) := by
  let u (t : ℝ) := (correction t).sqrt^m-1
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u,Function.comp_def] using (((Real.continuous_sqrt.continuousAt.tendsto.comp correction_lim).pow m).sub_const 1)
  have hdiff : Tendsto (fun t ↦ rawEnergy A W m t - weightedEnergy A W m t) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := h.2
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ (by
      simpa using hu.abs.mul_const B : Tendsto (fun t ↦ |u t| *B) atTop (𝓝 0))
    filter_upwards [hB] with t ht
    rw [Real.norm_eq_abs,raw_eq,← sub_one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have he := scalar_of_limit ((cont_raw A W m).sub h.1) hdiff
  change scalar (fun t ↦ rawEnergy A W m t - weightedEnergy A W m t) = 0 at he
  rwa [scalar_sub (raw_regular h) h,sub_eq_zero] at he

end ETProfile
