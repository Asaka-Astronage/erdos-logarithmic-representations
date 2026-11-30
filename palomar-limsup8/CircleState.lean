module

public import GramAlgebra
public import LogShift
public import Abel

@[expose] public section
open Filter Set MeasureTheory ET749 ETMean ETJets
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETCircle


variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma cont_angle (f : C(X × Torus,E)) : Continuous (fun x ↦ ∫ y, f (x,y) ∂haar) := by
  let L := (MeasureTheory.L1.integralCLM (α:=Torus) (E:=E) (μ:=haar)).comp
    (ContinuousMap.toLp (E:=E) 1 haar ℝ)
  have h (x : X) : L (f.curry x) = ∫ y, f (x,y) ∂haar := by
    change (MeasureTheory.L1.integralCLM (α:=Torus) (E:=E) (μ:=haar)) _ = _
    rw [← MeasureTheory.L1.integral_eq,MeasureTheory.L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=1) haar (f.curry x))
  exact (L.continuous.comp f.curry.continuous).congr h

def ang (W : Test Torus) (f : Test (ℝ×Torus)) (t : ℝ) : ℝ :=
  ∫ y, W y * f (t,y) ∂haar

lemma cont_ang (W : Test Torus) (f : Test (ℝ×Torus)) : Continuous (ang W f) :=
  cont_angle ⟨fun p ↦ W p.2 * f p, by fun_prop⟩

variable [ETMean.Windows]

lemma intg_ang (W : Test Torus) (f : Test (ℝ×Torus)) (k : ℕ) :
    IntervalIntegrable (ang W f) volume (botT k) (topT k) := (cont_ang W f).intervalIntegrable ..

omit [Windows] in
lemma intg_fiber (W : Test Torus) (f : Test (ℝ×Torus)) (t : ℝ) :
    Integrable (fun y ↦ W y * f (t,y)) haar := Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _)

def eval (W : Test Torus) (k : ℕ) (f : Test (ℝ×Torus)) : ℝ :=
  ave (fun _ t ↦ ang W f t) k

lemma eval_add (W : Test Torus) (k : ℕ) (f g : Test (ℝ×Torus)) :
    eval W k (f+g) = eval W k f+eval W k g := by
  have h : ang W (f+g) = fun t ↦ ang W f t+ang W g t := by
    funext t
    simp [ang,mul_add,integral_add (intg_fiber W f t) (intg_fiber W g t)]
  simp only [eval,ave,h,intervalIntegral.integral_add (intg_ang ..) (intg_ang ..),add_div]

lemma eval_smul (W : Test Torus) (k : ℕ) (r : ℝ) (f : Test (ℝ×Torus)) :
    eval W k (r • f) = r*eval W k f := by
  have h : ang W (r • f) = fun t ↦ r*ang W f t := by
    funext t
    simp [ang,smul_eq_mul,mul_left_comm (W _),integral_const_mul]
  simp only [eval,ave,h,intervalIntegral.integral_const_mul,mul_div_assoc]

def state (W : Test Torus) (hW : ∀ y, 0≤W y ∧ W y≤1) (k : ℕ) : State (ℝ×Torus) where
  E := {toFun:=eval W k, map_add':=eval_add W k, map_smul':=eval_smul W k}
  pos f hf := div_nonneg (intervalIntegral.integral_nonneg (endpoints k) (fun t _ ↦
      integral_nonneg fun y ↦ mul_nonneg (hW y).1 (hf (t,y)))) (pos_len k).le
  mass := by
    have h : ang W 1 = fun _ ↦ ∫ y, W y ∂haar := by ext t; simp [ang]
    change (∫ t in botT k..topT k, ang W 1 t) / lenT k ≤ 1
    rw [h,intervalIntegral.integral_const]
    simp only [width,smul_eq_mul]
    rw [mul_div_cancel_left₀ _ (pos_len k).ne']
    have hle := integral_mono (W.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (μ:=haar) (1:ℝ)) (fun y ↦ (hW y).2)
    simpa using hle

end ETCircle
