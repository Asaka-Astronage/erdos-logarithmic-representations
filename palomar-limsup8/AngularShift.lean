module

public import DiscShift
public import CapMean

@[expose] public section
open ET749 ETWave ETRadial ETFilter ETMean ETCircle ETProfile ETDiscShift Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace ETAngle

lemma small_translation (W : C(Torus,ℝ)) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ u : ℝ, |u|<δ → ∀ x : Torus, |W (x-(u:Torus))-W x|≤ε := by
  let f : C(ℝ×Torus,ℝ) := ⟨fun p ↦ W (p.2-(p.1:Torus)),by fun_prop⟩
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (f.curry.continuousAt (x:=0)) ε hε
  refine ⟨δ,hδ,fun u hu x ↦ ?_⟩
  have he := h (x:=u) (by simpa [Real.dist_eq] using hu)
  rw [dist_eq_norm] at he
  have hn := (f.curry u-f.curry 0).norm_coe_le_norm x
  simpa [f,Real.norm_eq_abs] using hn.trans he.le

lemma cint {f : Torus → ℝ} (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma translated_bound (W : C(Torus,ℝ)) (u : Torus → ℝ) (hu : Continuous u) (hu₀ : ∀ x, 0≤u x)
    (d : Torus) {ε : ℝ} (hd : ∀ x, |W (x-d)-W x|≤ε) :
    |(∫ x, W x*u (x+d) ∂haar) - ∫ x, W x*u x ∂haar| ≤ ε*(∫ x, u x ∂haar) := by
  have hc : Continuous (fun x ↦ W (x-d)) := W.continuous.comp (continuous_id.sub continuous_const)
  have ha := integral_add_right_eq_self (μ:=haar) (fun x : Torus ↦ W (x-d)*u x) d
  simp only [add_sub_cancel_right] at ha
  rw [ha,← integral_sub (f:=fun x ↦ W (x-d)*u x) (g:=fun x ↦ W x*u x) (cint (hc.mul hu)) (cint (W.continuous.mul hu)),← integral_const_mul]
  have he := norm_integral_le_integral_norm (μ:=haar) (fun x ↦ W (x-d)*u x-W x*u x)
  rw [Real.norm_eq_abs] at he
  apply he.trans
  apply integral_mono (cint (((hc.mul hu).sub (W.continuous.mul hu)).norm)) (cint (continuous_const.mul hu))
  intro x
  simp only [Pi.mul_apply,Pi.sub_apply,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hu₀ x)]
  exact mul_le_mul_of_nonneg_right (hd x) (hu₀ x)

def observed (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) (z : ℂ) (t : ℝ) : ℝ :=
  ∫ x, W x * ‖wave A t x z‖^(2*m) ∂haar

lemma observed_estimate (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) (t : ℝ) {z : ℂ} (hz : ‖z‖<1)
    {ε : ℝ} (hd : ∀ x, |W (x-delta t z)-W x|≤ε) :
    |observed A W m z t - factor z^m*rawEnergy A W m (t+lag z)| ≤
      factor z^m*ε*rawEnergy A 1 m (t+lag z) := by
  let b := t+lag z
  let L := factor z^m*pref b^(2*m)
  have hL : 0≤L := mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
    (pow_nonneg (Real.exp_pos _).le _)
  let U (x : Torus) := ‖fval A b x‖^(2*m)
  have hu : Continuous U := ((cont_fval A).comp (continuous_const.prodMk continuous_id)).norm.pow _
  have he := translated_bound W U hu (fun x ↦ pow_nonneg (norm_nonneg _) _) (delta t z) hd
  have hobs : observed A W m z t = L*(∫ x, W x*U (x+delta t z) ∂haar) := by
    unfold observed
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by dsimp [U,L,b]; rw [wave_power A t x hz]; ring
  rw [hobs]
  simp only [rawEnergy,ang,integrand,ContinuousMap.coe_mk,ContinuousMap.one_apply,one_mul]
  change |L*(∫ x, W x*U (x+delta t z) ∂haar) - factor z^m*(pref b^(2*m)*(∫ x, W x*U x ∂haar))| ≤ _
  rw [← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hL]
  apply (mul_le_mul_of_nonneg_left he hL).trans
  dsimp [L,U,b]
  ring_nf
  rfl

end ETAngle
