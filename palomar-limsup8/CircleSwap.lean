module

public import CircleState

@[expose] public section
open ET749 ETMean ETCircle ETJets Filter Set MeasureTheory
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETCircle


def innerCircle (J : C((ℝ×Torus)×Torus,ℝ)) : Test (ℝ×Torus) :=
  ⟨fun p ↦ ∫ y, J (p,y) ∂haar,cont_angle J⟩

def switchAngles (W : Test Torus) (J : C((ℝ×Torus)×Torus,ℝ)) : C(ℝ×Torus,ℝ) :=
  ⟨fun q ↦ ∫ x, W x*J ((q.1,x),q.2) ∂haar,cont_angle (X:=ℝ×Torus)
    ⟨fun p : (ℝ×Torus)×Torus ↦ W p.2*J ((p.1.1,p.2),p.1.2),by fun_prop⟩⟩

lemma swap_angles_at (W : Test Torus) (J : C((ℝ×Torus)×Torus,ℝ)) (t : ℝ) :
    ang W (innerCircle J) t = ∫ y, switchAngles W J (t,y) ∂haar := by
  let f (p : Torus×Torus) := W p.1*J ((t,p.1),p.2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h := integral_integral_swap (f:=fun x y ↦ W x*J ((t,x),y))
    (hc.integrable_of_hasCompactSupport (μ:=haar.prod haar) (.of_compactSpace _))
  simpa only [ang,innerCircle,ContinuousMap.coe_mk,integral_const_mul,switchAngles] using h

lemma cut_integrable (f : C(ℝ×Torus,ℝ)) (a b : ℝ) :
    Integrable (fun p ↦ f p) ((volume.restrict (uIoc a b)).prod haar) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  change IntegrableOn (fun p ↦ f p) (uIoc a b ×ˢ univ) (volume.prod haar)
  exact (f.continuous.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)).mono_set
    (Set.prod_mono_left uIoc_subset_uIcc)

variable [ETMean.Windows]

lemma circle_swap (W : Test Torus) (k : ℕ) (J : C((ℝ×Torus)×Torus,ℝ)) :
    eval W k (innerCircle J) = ∫ y, ave (fun _ t ↦ switchAngles W J (t,y)) k ∂haar := by
  simp only [eval,ave,swap_angles_at,integral_div]
  rw [intervalIntegral_integral_swap (f:=fun t y ↦ switchAngles W J (t,y)) (cut_integrable ..)]

end ETCircle
