module

public import Profiles
public import DiscFamily

@[expose] public section
open ET749 ETWave ETRadial ETFilter ETMean ETCircle ETProfile Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace ETDiscShift

def lag (z : ℂ) : ℝ := -Real.log (beta z).re
def angleR (t : ℝ) (z : ℂ) := -rate t*(beta z).im/(4*Real.pi)
def delta (t : ℝ) (z : ℂ) : Torus := (angleR t z : ℝ)
def factor (z : ℂ) : ℝ := (Real.sqrt (1-‖z‖^2))⁻¹

lemma rate_shift (t : ℝ) {z : ℂ} (hz : ‖z‖<1) : rate (t+lag z) = rate t*(beta z).re := by
  rw [rate,lag,neg_add,neg_neg,Real.exp_add,Real.exp_log (beta_pos hz)]
  rfl

lemma phase_add (x y : Torus) : phase (x+y) = phase x*phase y := by
  simp only [phase,fourier_one,AddCircle.toCircle_add,Circle.coe_mul]
lemma phase_at (u : ℝ) : phase (u : Torus) = Complex.exp ((2*Real.pi*u:ℝ)*Complex.I) := by
  rw [phase,fourier_coe_apply]
  push_cast
  ring_nf

lemma argument_shift (t : ℝ) (x : Torus) {z : ℂ} (hz : ‖z‖<1) :
    argument t x z = (rad (t+lag z):ℂ)*phase (x+delta t z) := by
  rw [argument,phase_add,delta,phase_at,rad,Complex.ofReal_exp,rate_shift t hz]
  unfold angleR
  have he : -(rate t:ℂ)*beta z/2 =
      ((-(rate t*(beta z).re)/2:ℝ):ℂ)+((2*Real.pi*(-rate t*(beta z).im/(4*Real.pi)):ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  rw [he,Complex.exp_add]
  ring

lemma amp_sq (z : ℂ) : ‖amp z‖^2 = ‖1-z‖⁻¹ := by
  rw [amp,← Complex.ofReal_neg,Complex.norm_cpow_real,Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow,inv_pow,Real.sq_sqrt (norm_nonneg _)]

lemma scale_shift (t : ℝ) {z : ℂ} (hz : ‖z‖<1) :
    (pref t*‖amp z‖)^2 = factor z*pref (t+lag z)^2 := by
  have hb : 0<1-‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))
  have hd : 0<‖1-z‖ := norm_pos_iff.mpr (ne_sub hz)
  have hf : 0≤factor z := inv_nonneg.mpr (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg hf (sq_nonneg _))).mp
  rw [mul_pow (pref t) ‖amp z‖,mul_pow (factor z) (pref (t+lag z)^2),mul_pow (pref t^2) (‖amp z‖^2),amp_sq,← pow_mul,← pow_mul,
    pref_four,pref_four,rate_shift t hz,beta_re hz,factor]
  simp only [inv_pow,Real.sq_sqrt hb.le]
  field_simp

lemma wave_power (A : Set ℕ) (t : ℝ) (x : Torus) {z : ℂ} (hz : ‖z‖<1) (m : ℕ) :
    ‖wave A t x z‖^(2*m) =
      factor z^m * (pref (t+lag z)^(2*m)*‖fval A (t+lag z) (x+delta t z)‖^(2*m)) := by
  change ‖(pref t:ℂ)*amp z*gen (ind A) (argument t x z)‖^(2*m) = _
  rw [argument_shift t x hz]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<pref t from Real.exp_pos _),fval]
  rw [mul_pow,pow_mul (pref t*‖amp z‖),scale_shift t hz,mul_pow,pow_mul]
  ring

end ETDiscShift
