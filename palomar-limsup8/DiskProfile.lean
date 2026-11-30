module

public import AngularShift
public import AverageShift
public import DiscFamily

@[expose] public section

open ET749 ETWave ETRadial ETFilter ETMean ETCircle ETDisc ETProfile ETDiscShift ETAngle ETAvg Filter MeasureTheory Set
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETDiskProfile

variable [ETMean.Windows]

theorem profile_limit (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ)
    (hW : regular (weightedEnergy A W m)) (h₁ : regular (weightedEnergy A 1 m))
    {R : ℝ} (hR₀ : 0≤R) (hR : R<1) :
    Tendsto (fun k ↦ eval W k ((basisFamily A).meanPower R hR₀ hR m)) (↑UF : Filter ℕ)
      (𝓝 ((Real.sqrt (1-R^2))⁻¹^m * scalar (weightedEnergy A W m))) := by
  let Z (y : Torus) : ℂ := (R:ℂ)*phase y
  have normZ y : ‖Z y‖=R := by simp [Z,norm_phase,Real.norm_eq_abs,abs_of_nonneg hR₀]
  have hz y : ‖Z y‖<1 := (normZ y).trans_lt hR
  have hZ : Continuous Z := continuous_const.mul phase_cont
  have hb : Continuous (fun y ↦ beta (Z y)) := continuous_iff_continuousAt.mpr fun y ↦
    (holo_beta (hz y)).continuousAt.comp (f:=Z) hZ.continuousAt
  let L := (Real.sqrt (1-R^2))⁻¹^m
  have hL : 0≤L := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have eL (y : Torus) : factor (Z y)^m=L := by simp [factor,normZ,L]
  let d : C(Torus,ℝ) := ⟨fun y ↦ lag (Z y),by
    unfold lag
    exact ((Complex.continuous_re.comp hb).log (fun y ↦ (beta_pos (hz y)).ne')).neg⟩
  let j : C(Torus,ℝ) := ⟨fun y ↦ -(beta (Z y)).im/(4*Real.pi), (Complex.continuous_im.comp hb).neg.div_const _⟩
  let G := basisFamily A
  let J : C(((ℝ×Torus)×Torus),ℝ) :=
    ⟨fun p ↦ ‖wave A p.1.1 p.1.2 (Z p.2)‖^(2*m), (G.cont R hR₀ hR).norm.pow _⟩
  let F := switchAngles W J
  have hF (y : Torus) : Continuous (fun t ↦ F (t,y)) := F.continuous.comp (continuous_id.prodMk continuous_const)
  have hscalar := raw_mean hW
  have hreg := raw_regular hW
  have reg1 := raw_regular h₁
  obtain ⟨B,hB⟩ := reg1.2
  obtain ⟨b,hb'⟩ := eventually_atTop.mp hB
  have hB₀ : 0≤B := (abs_nonneg _).trans (hb' b le_rfl)
  have hlocal (ε : ℝ) (hε : 0<ε) : ∀ᶠ t : ℝ in atTop, ∀ y,
      |F (t,y)-L*rawEnergy A W m (t+d y)|≤ε := by
    let e := ε/(L*B+1)
    have hn : 0<L*B+1 := by positivity
    have he : 0<e := div_pos hε hn
    obtain ⟨η,hη,hη'⟩ := small_translation W he
    have ht : Tendsto (fun t ↦ rate t*‖j‖) atTop (𝓝 0) := by simpa using rate_lim.mul_const ‖j‖
    filter_upwards [eventually_ge_atTop (b+‖d‖), ht.eventually_lt_const hη] with t htb hta y
    have hangle : |angleR t (Z y)|<η := by
      have eq : angleR t (Z y)=rate t*j y := by dsimp [angleR,j]; ring
      rw [eq,abs_mul,abs_of_pos (show 0<rate t from Real.exp_pos _)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show |j y|≤‖j‖ from j.norm_coe_le_norm y) (Real.exp_pos _).le) hta
    have hs := observed_estimate A W m t (hz y) (hη' _ hangle)
    rw [eL] at hs
    have hd' := d.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hd'
    have hbd := hb' (t+d y) (by linarith [neg_abs_le (d y)])
    change |observed A W m (Z y) t - L*rawEnergy A W m (t+lag (Z y))|≤_
    apply hs.trans
    have hB' : rawEnergy A 1 m (t+lag (Z y))≤B := (le_abs_self _).trans hbd
    have ee : e*(L*B+1)=ε := div_mul_cancel₀ _ hn.ne'
    nlinarith only [mul_le_mul_of_nonneg_left hB' (mul_nonneg hL he.le),ee,he.le]
  have h := uniform_shift (fun y t ↦ F (t,y)) _ hF hreg L (fun y ↦ d y)
    (D:=‖d‖) (fun y ↦ d.norm_coe_le_norm y) hlocal
  have H := circle_limit F _ hreg L h
  rw [hscalar] at H
  simpa only [show (fun k ↦ eval W k ((basisFamily A).meanPower R hR₀ hR m)) =
    (fun k ↦ ∫ y, ave (fun _ t ↦ F (t,y)) k ∂haar) from funext fun k ↦ circle_swap W k J] using H

end ETDiskProfile
