module

public import Radial
public import Projection

@[expose] public section

open ET749 ETWave ETRadial ETEval ETProjection ETMean ETCircle MeasureTheory Finset Filter Set
open scoped Topology
noncomputable section
namespace ETFilter

def fval (A : Set ℕ) (t : ℝ) (x : Torus) := gen (ind A) ((rad t:ℂ)*phase x)
lemma cont_fval (A : Set ℕ) : Continuous (fun p : ℝ×Torus ↦ fval A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hn : ‖(rad p.1:ℂ)*phase p.2‖<1 := by simp [norm_mul,norm_phase,Real.norm_eq_abs,abs_of_pos (rad_pos _),rad_lt]
  have hp : Continuous (fun q : ℝ×Torus ↦ (rad q.1:ℂ)*phase q.2) :=
    (Complex.continuous_ofReal.comp (rad_cont.comp continuous_fst)).mul (phase_cont.comp continuous_snd)
  exact (gen_holo (bdd_ind A) hn).continuousAt.comp (f:=fun q : ℝ×Torus ↦ (rad q.1:ℂ)*phase q.2) (hp.continuousAt (x:=p))

def integrand (A : Set ℕ) (m : ℕ) : C(ℝ×Torus,ℝ) :=
  ⟨fun p ↦ ‖fval A p.1 p.2‖^(2*m),(cont_fval A).norm.pow _⟩
def weightedEnergy (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) (t : ℝ) :=
  scale (rad t)^m*ang W (integrand A m) t

lemma cont_energy (A : Set ℕ) (W : C(Torus,ℝ)) (m : ℕ) : Continuous (weightedEnergy A W m) := by
  unfold weightedEnergy scale
  exact (Real.continuous_sqrt.comp (continuous_const.sub (rad_cont.pow 2)) |>.pow m).mul (cont_ang ..)

lemma fval_square (A : Set ℕ) (t : ℝ) (x : Torus) :
    fval A t x ^ 2 = gen (fun n ↦ (r A n:ℝ)) ((rad t:ℂ)*phase x) := gen_sq A (by
      simp [norm_mul,norm_phase,Real.norm_eq_abs,abs_of_pos (rad_pos _),rad_lt])

lemma unfiltered_X (A : Set ℕ) (t : ℝ) : weightedEnergy A 1 1 t = X A t := by
  simp only [weightedEnergy,pow_one,ang,ContinuousMap.one_apply,one_mul,integrand,ContinuousMap.coe_mk,
    two_mul, X,total,fval]
  rw [parseval (bdd_ind A) (rad_pos t).le (rad_lt t)]
  congr 2
  funext n
  unfold ind; split <;> norm_num

lemma unfiltered_V (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) (t : ℝ) :
    weightedEnergy A 1 2 t = V A t := by
  have hv : Bdd (fun n ↦ (r A n:ℝ)) := ⟨K,fun n ↦ by simpa using hK n⟩
  have h (x : Torus) : ‖fval A t x‖^(2*2) =
      ‖gen (fun n ↦ (r A n:ℝ)) ((rad t:ℂ)*phase x)‖^2 := by
    rw [← fval_square,norm_pow,pow_mul]
  simp only [weightedEnergy,ang,ContinuousMap.one_apply,one_mul,integrand,ContinuousMap.coe_mk,h,
    parseval hv (rad_pos t).le (rad_lt t),V,moment,avg,scale_sq (rad_pos t).le (rad_lt t)]

lemma energy_range (A : Set ℕ) (W : C(Torus,ℝ)) (hW : ∀ x, 0≤W x ∧ W x≤1) (m : ℕ) (t : ℝ) :
    0 ≤ weightedEnergy A W m t ∧ weightedEnergy A W m t ≤ weightedEnergy A 1 m t := by
  have h0 (x : Torus) : 0 ≤ integrand A m (t,x) := pow_nonneg (norm_nonneg _) _
  refine ⟨mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (integral_nonneg fun x ↦ mul_nonneg (hW x).1 (h0 x)),?_⟩
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg _) _)
  exact integral_mono (intg_fiber ..) (intg_fiber ..) (fun x ↦ mul_le_mul_of_nonneg_right (hW x).2 (h0 x))

lemma subtract_mask (A : Set ℕ) (H m : ℕ) (t : ℝ) :
    weightedEnergy A (mask H) m t = weightedEnergy A 1 m t -
      scale (rad t)^m*(∫ x, ‖detect H x‖^2*‖fval A t x‖^(2*m) ∂haar) := by
  dsimp [weightedEnergy,ang,integrand,mask]
  simp only [one_mul,sub_mul]
  rw [integral_sub]
  · ring
  · exact (show Continuous (fun x ↦ ‖fval A t x‖^(2*m)) from
      ((cont_fval A).comp (continuous_const.prodMk continuous_id)).norm.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (show Continuous (fun x ↦ ‖detect H x‖^2*‖fval A t x‖^(2*m)) from
      ((detect H).continuous.norm.pow 2).mul (((cont_fval A).comp (continuous_const.prodMk continuous_id)).norm.pow _)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma Q_upper (A : Set ℕ) (H : ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ)≤K) (t : ℝ) :
    weightedEnergy A (mask H) 2 t ≤ V A t - (detR H (rad t))^2*(X A t)^4 := by
  have hv : Bdd (fun n ↦ (r A n:ℝ)) := ⟨K,fun n ↦ by simpa using hK n⟩
  have hp := filtered_lower H hv (rad_pos t).le (rad_lt t)
  have hf (x : Torus) : ‖detect H x * gen (fun n ↦ (r A n:ℝ)) ((rad t:ℂ)*phase x)‖^2 =
      ‖detect H x‖^2 * ‖fval A t x‖^(2*2) := by rw [norm_mul,mul_pow,← fval_square,norm_pow,pow_mul]
  simp only [hf] at hp
  rw [subtract_mask,unfiltered_V A hK,scale_sq (rad_pos t).le (rad_lt t)]
  have he : X A t^2=(1-rad t^2)*mass (fun n ↦ (r A n:ℝ)) (rad t^2) :=
    total_sq A (rad_pos t).le (rad_lt t)
  have hh := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (pow_le_one₀ (rad_pos t).le (rad_lt t).le) : 0≤1-rad t^2)
  rw [show X A t^4=(X A t^2)^2 by ring,he]
  nlinarith only [hh]

end ETFilter
