module

public import Hardy
public import LogShift

@[expose] public section
open Filter Set ET749
open scoped Topology
noncomputable section
namespace ETWave

lemma gen_holo {v : ℕ → ℝ} (hv : Bdd v) {z : ℂ} (hz : ‖z‖<1) : DifferentiableAt ℂ (gen v) z := by
  obtain ⟨R,hr,hR⟩ := exists_between hz
  obtain ⟨K,hK⟩ := hv
  have hp := (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) hR).mul_left K
  apply (Complex.differentiableOn_tsum_of_summable_norm (F:=fun n (w:ℂ) ↦ (v n:ℂ)*w^n) hp
    (fun n ↦ ((differentiable_const _).mul (differentiable_id.pow n)).differentiableOn)
    (Metric.isOpen_ball (x:=(0:ℂ)) (ε:=R)) ?_).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,dist_zero_right] using hr))
  intro n w hw
  have h : ‖w‖<R := by simpa [Metric.mem_ball,dist_zero_right] using hw
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hK n) (pow_le_pow_left₀ (norm_nonneg _) h.le _) (by positivity)
    ((abs_nonneg _).trans (hK n))

def rate (t : ℝ) := Real.exp (-t)
def beta (z : ℂ) := (1+z)/(1-z)
def amp (z : ℂ) := (1-z)^((-(1/2:ℝ)):ℂ)

lemma norm_pos_sub {z : ℂ} (hz : ‖z‖<1) : 0 < (1-z).re := by
  simp only [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm z]

lemma ne_sub {z : ℂ} (hz : ‖z‖<1) : 1-z ≠ 0 := by
  intro he
  simpa [he] using norm_pos_sub hz

lemma beta_re {z : ℂ} (hz : ‖z‖<1) : (beta z).re = (1-‖z‖^2)/‖1-z‖^2 := by
  simp only [beta,Complex.div_re,Complex.add_re,Complex.one_re,Complex.sub_re,Complex.add_im,
    Complex.one_im,Complex.sub_im,zero_add,zero_sub,Complex.sq_norm]
  rw [Complex.normSq_apply z]
  ring

lemma beta_pos {z : ℂ} (hz : ‖z‖<1) : 0 < (beta z).re := by
  rw [beta_re hz]
  exact div_pos (by nlinarith [norm_nonneg z,mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)])
    (by positivity [norm_pos_iff.mpr (ne_sub hz)])

lemma holo_beta {z : ℂ} (hz : ‖z‖<1) : DifferentiableAt ℂ beta z :=
by
  unfold beta
  fun_prop (disch := exact ne_sub hz)

lemma holo_amp {z : ℂ} (hz : ‖z‖<1) : DifferentiableAt ℂ amp z :=
  ((differentiableAt_const _).sub differentiableAt_id).cpow_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl (norm_pos_sub hz)))

lemma phase_cont : Continuous phase := (fourier 1).continuous

def argument (t : ℝ) (x : Torus) (z : ℂ) := Complex.exp (-(rate t:ℂ)*beta z/2)*phase x

lemma argument_norm (t : ℝ) (x : Torus) (z : ℂ) :
    ‖argument t x z‖ = Real.exp (-(rate t)*(beta z).re/2) := by
  simp [argument,Complex.norm_exp,norm_phase,Complex.div_re,Complex.mul_re]

lemma argument_mem (t : ℝ) (x : Torus) {z : ℂ} (hz : ‖z‖<1) : ‖argument t x z‖<1 := by
  rw [argument_norm,← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  have := mul_pos (Real.exp_pos (-t)) (beta_pos hz)
  unfold rate
  linarith

def wave (A : Set ℕ) (t : ℝ) (x : Torus) (z : ℂ) :=
  (Real.exp (-t/4) : ℂ)*amp z*gen (ind A) (argument t x z)

lemma wave_holo (A : Set ℕ) (t : ℝ) (x : Torus) :
    DifferentiableOn ℂ (wave A t x) (Metric.ball 0 1) := by
  intro z hz
  have h : ‖z‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  apply DifferentiableAt.differentiableWithinAt
  have h₁ : DifferentiableAt ℂ (argument t x) z :=
    ((((differentiableAt_const _).mul (holo_beta h)).div_const 2).cexp).mul_const _
  exact ((differentiableAt_const _).mul (holo_amp h)).mul ((gen_holo (bdd_ind A) (argument_mem t x h)).comp z h₁)

#print axioms wave_holo
end ETWave
