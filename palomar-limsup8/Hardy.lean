module

public import Abel

@[expose] public section
open ET749 MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ETHardy
def discSeries (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z, ‖z‖ < 1 → HasSum (fun n ↦ a n * z^n) (f z)

def taylor (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) * iteratedDeriv n f 0

lemma disc_taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) : discSeries f (taylor f) := by
  intro z hz
  have h := Complex.hasSum_taylorSeries_on_ball hf (by simpa [Metric.mem_ball,dist_zero_right] using hz :
    z ∈ Metric.ball 0 1)
  convert h using 1
  funext n
  simp [taylor,smul_eq_mul]
  ring

def convolution (a b : ℕ → ℂ) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1*b p.2
lemma series_mul {f g : ℂ → ℂ} {a b : ℕ → ℂ} (hf : discSeries f a) (hg : discSeries g b) :
    discSeries (fun z ↦ f z*g z) (convolution a b) := by
  intro z hz
  have hs := (hf z hz).summable.norm
  have ht := (hg z hz).summable.norm
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs ht).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs ht,(hf z hz).tsum_eq,(hg z hz).tsum_eq] at h
  convert h using 1
  funext n
  rw [convolution,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp,pow_add]
  ring

private def coeffZ (a : ℕ → ℂ) : ℤ → ℂ
  | .ofNat n => a n
  | .negSucc _ => 0

private lemma coeff_eq (F : C(Torus,ℂ)) (a : ℕ → ℂ)
    (h : ∀ x, HasSum (fun n : ℕ ↦ a n * phase x^n) (F x)) : fourierCoeff F = coeffZ a := by
  apply fourierCoeff_eq_of_hasSum
  intro x
  have hnat : HasSum (fun n : ℕ ↦ fourier (n:ℤ) x • coeffZ a (n:ℤ)) (F x) := by
    convert h x using 1
    funext n
    rw [smul_eq_mul,← phase_pow,mul_comm]
    rfl
  simpa using hnat.of_nat_of_neg_add_one (f:=fun n : ℤ ↦ fourier n x • coeffZ a n)
    (m':=0) (by change HasSum (fun n : ℕ ↦ fourier (Int.negSucc n) x • (0:ℂ)) 0; simp)

lemma circle_coeff (F : C(Torus,ℂ)) (a : ℕ → ℂ)
    (h : ∀ x, HasSum (fun n : ℕ ↦ a n * phase x^n) (F x)) (n : ℕ) : fourierCoeff F (n:ℤ) = a n := by
  rw [coeff_eq F a h]; rfl

/-- Parseval with arbitrary complex coefficients on the physical or the auxiliary circle. -/
lemma circle_parseval (F : C(Torus,ℂ)) (a : ℕ → ℂ)
    (h : ∀ x, HasSum (fun n : ℕ ↦ a n * phase x^n) (F x)) :
    HasSum (fun n ↦ ‖a n‖^2) (∫ x, ‖F x‖^2 ∂haar) := by
  have hc := coeff_eq F a h
  have hp := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E:=ℂ) 2 haar ℂ F)
  have hae := ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) haar F
  rw [(fourierCoeff_congr_ae hae).trans hc] at hp
  have hi := integral_congr_ae (hae.fun_comp fun a : ℂ ↦ ‖a‖^2)
  simp only [Function.comp_apply] at hi
  rw [hi] at hp
  have hp' := hp.nat_add_neg_add_one
  change HasSum (fun n : ℕ ↦ ‖a n‖^2 + ‖(0:ℂ)‖^2) _ at hp'
  simpa using hp'

lemma disc_parseval {f : ℂ → ℂ} {a : ℕ → ℂ} (hf : discSeries f a)
    (hc : ContinuousOn f (Metric.ball 0 1)) {R : ℝ} (hR : 0≤R) (hr : R<1) :
    HasSum (fun n ↦ ‖a n‖^2 * (R^2)^n) (∫ x : Torus, ‖f (R*phase x)‖^2 ∂haar) := by
  have hnorm (x : Torus) : ‖(R:ℂ)*phase x‖ < 1 := by simpa [norm_mul,norm_phase,Real.norm_eq_abs,abs_of_nonneg hR] using hr
  have hφ : Continuous phase := (fourier 1).continuous
  let F : C(Torus,ℂ) := ⟨fun x ↦ f ((R:ℂ)*phase x),hc.comp_continuous (continuous_const.mul hφ) (fun x ↦ by
    simpa [Metric.mem_ball,dist_zero_right] using hnorm x)⟩
  have h := circle_parseval F (fun n ↦ a n*(R:ℂ)^n) (fun x ↦ by
    simpa [F,mul_pow,mul_assoc] using hf ((R:ℂ)*phase x) (hnorm x))
  convert h using 1
  funext n
  rw [norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,pow_right_comm]

end ETHardy
