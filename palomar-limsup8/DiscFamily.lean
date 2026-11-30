module

public import DiskWave
public import CircleState

@[expose] public section
open ET749 ETHardy ETWave ETCircle ETJets Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace ETDisc
variable {Ω : Type*} [TopologicalSpace Ω]

structure Family (Ω : Type*) [TopologicalSpace Ω] where
  F : Ω → ℂ → ℂ
  holo : ∀ y, DifferentiableOn ℂ (F y) (Metric.ball 0 1)
  cont : ∀ R : ℝ, 0≤R → R<1 → Continuous (fun p : Ω×Torus ↦ F p.1 ((R:ℂ)*phase p.2))

def Family.circ (G : Family Ω) (R : ℝ) (h₀ : 0≤R) (h : R<1) : C(Ω×Torus,ℂ) := ⟨_, G.cont R h₀ h⟩
def Family.half (G : Family Ω) := G.circ (1/2) (by norm_num) (by norm_num)
def Family.coef (G : Family Ω) (n : ℕ) : Wave Ω :=
  ⟨fun y ↦ (2:ℂ)^n * fourierCoeff (G.half.curry y) (n:ℤ), by
    apply continuous_const.mul
    exact cont_angle ⟨fun p ↦ fourier (-(n:ℤ)) p.2 • G.half p,by fun_prop⟩⟩

lemma Family.coef_value (G : Family Ω) (n : ℕ) (y : Ω) : G.coef n y = taylor (G.F y) n := by
  have hs := disc_taylor (G.holo y)
  have h := circle_coeff (G.half.curry y) (fun j ↦ taylor (G.F y) j*(1/2:ℂ)^j)
    (fun x ↦ by
      have hnorm : ‖(1/2:ℂ)*phase x‖<1 := by rw [norm_mul,norm_phase,mul_one]; norm_num
      convert hs _ hnorm using 1
      · funext j; rw [mul_pow]; ring
      · norm_num [Family.half,Family.circ]) n
  change (2:ℂ)^n * fourierCoeff (G.half.curry y) (n:ℤ) = _
  rw [h]
  rw [← mul_assoc, mul_comm ((2:ℂ)^n),mul_assoc,← mul_pow]
  norm_num

lemma Family.series (G : Family Ω) (y : Ω) : discSeries (G.F y) (fun i ↦ G.coef i y) := by
  simpa only [G.coef_value] using disc_taylor (G.holo y)

def Family.meanPower (G : Family Ω) (R : ℝ) (h₀ : 0≤R) (h : R<1) (m : ℕ) : Test Ω :=
  ⟨fun y ↦ ∫ x : Torus, ‖G.F y ((R:ℂ)*phase x)‖^(2*m) ∂haar,
    cont_angle ⟨_,(G.cont R h₀ h).norm.pow _⟩⟩

lemma Family.spectral (G : Family Ω) (y : Ω) {R : ℝ} (h₀ : 0≤R) (hR : R<1) :
    HasSum (fun n ↦ ‖G.coef n y‖^2 * (R^2)^n) (G.meanPower R h₀ hR 1 y) := by
  simpa only [Family.meanPower,ContinuousMap.coe_mk,Nat.mul_one] using
    disc_parseval (G.series y) (G.holo y).continuousOn h₀ hR

def Family.square (G : Family Ω) : Family Ω where
  F y z := G.F y z * G.F y z
  holo y := (G.holo y).mul (G.holo y)
  cont R h₀ h := (G.cont R h₀ h).mul (G.cont R h₀ h)

lemma Family.square_spectral (G : Family Ω) (y : Ω) {R : ℝ} (h₀ : 0≤R) (hR : R<1) :
    HasSum (fun n ↦ ‖convolution (fun i ↦ G.coef i y) (fun i ↦ G.coef i y) n‖^2*(R^2)^n)
      (G.meanPower R h₀ hR 2 y) := by
  have h := disc_parseval (series_mul (G.series y) (G.series y)) (G.square.holo y).continuousOn h₀ hR
  convert h using 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by dsimp only; rw [norm_mul]; ring

def basisFamily (A : Set ℕ) : Family (ℝ×Torus) where
  F p := wave A p.1 p.2
  holo p := wave_holo A p.1 p.2
  cont R h₀ h := by
    let Z (p : (ℝ×Torus)×Torus) : ℂ := (R:ℂ)*phase p.2
    have hZ : Continuous Z := continuous_const.mul (phase_cont.comp continuous_snd)
    have hz p : ‖Z p‖<1 := by simp [Z,norm_phase,Real.norm_eq_abs,abs_of_nonneg h₀,h]
    have hβ : Continuous (fun p ↦ beta (Z p)) := continuous_iff_continuousAt.mpr fun p ↦
      (holo_beta (hz p)).continuousAt.comp (f:=Z) hZ.continuousAt
    have hα : Continuous (fun p ↦ amp (Z p)) := continuous_iff_continuousAt.mpr fun p ↦
      (holo_amp (hz p)).continuousAt.comp (f:=Z) hZ.continuousAt
    let U (p : (ℝ×Torus)×Torus) := argument p.1.1 p.1.2 (Z p)
    have hU : Continuous U := by
      have hphase : Continuous (fun p : (ℝ×Torus)×Torus ↦ phase p.1.2) := phase_cont.comp (continuous_snd.comp continuous_fst)
      unfold U argument rate
      fun_prop (disch := assumption)
    have hg : Continuous (fun p ↦ gen (ind A) (U p)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (gen_holo (bdd_ind A) (argument_mem p.1.1 p.1.2 (hz p))).continuousAt.comp (f:=U) hU.continuousAt
    change Continuous (fun p : (ℝ×Torus)×Torus ↦ (Real.exp (-p.1.1/4):ℂ)*amp (Z p)*gen (ind A) (U p))
    fun_prop (disch := assumption)

end ETDisc
