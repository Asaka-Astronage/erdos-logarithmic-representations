module

public import LinearLoss
public import ScalarMean
public import ScaleGap

@[expose] public section
open ET749 ETWave ETRadial ETEval ETMean ETCircle ETFilter ETJets MeasureTheory Finset Filter Set
open scoped Topology Pointwise
set_option linter.concreteInstances false
noncomputable section
namespace ETCap

attribute [local fun_prop] rad_cont

lemma regular_X (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ)≤K) : regular (X A) := by
  refine ⟨(cont_energy A 1 1).congr (unfiltered_X A),Real.sqrt K,.of_forall fun t ↦ ?_⟩
  simpa [abs_of_nonneg (X_bd A hK t).1] using (X_bd A hK t).2
lemma regular_V (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ)≤K) : regular (V A) := by
  refine ⟨(cont_energy A 1 2).congr (unfiltered_V A hK),K^2,.of_forall fun t ↦ ?_⟩
  simpa [abs_of_nonneg (V_bd A hK t).1] using (V_bd A hK t).2

lemma regular_mask_X (A : Set ℕ) (H : ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) :
    regular (weightedEnergy A (mask H) 1) := by
  refine ⟨cont_energy ..,Real.sqrt K,.of_forall fun t ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := energy_range A _ (mask_range H) 1 t
  rw [abs_of_nonneg h₁,← ge_iff_le]
  rw [unfiltered_X] at h₂
  exact h₂.trans (X_bd A hK t).2
lemma regular_mask_Q (A : Set ℕ) (H : ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) :
    regular (weightedEnergy A (mask H) 2) := by
  refine ⟨cont_energy ..,K^2,.of_forall fun t ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := energy_range A _ (mask_range H) 2 t
  rw [abs_of_nonneg h₁]
  rw [unfiltered_V A hK] at h₂
  exact h₂.trans (V_bd A hK t).2

variable [ETMean.Windows]

lemma level_mean (A : Set ℕ) {N : ℕ} (hA : ∀ n≥N, n∈A+A) (h7 : ∀ n≥N, r A n≤7)
    {K : ℝ} (hK : ∀ n, (r A n:ℝ)≤K) :
    scalar (V A) ≤ 8*scalar (fun t ↦ X A t^2)-12 := by
  let f (t : ℝ) := 8*X A t^2-12
  let e (t : ℝ) := 12*((1-rad t^2)*N)+(K^2+16)*((1-rad t^2)*N+scale (rad t)*Real.sqrt K)
  have hx := regular_X A hK
  have hf : regular f := ((regular.const 8).mul hx.sq).sub (regular.const 12)
  have hc : Continuous e := by unfold e scale; fun_prop (disch := exact rad_cont)
  have hlim : Tendsto e atTop (𝓝 0) := by
    have a := ((tendsto_const_nhds (x:=(1:ℝ))).sub (rad_lim.pow 2)).mul_const (N:ℝ)
    have b := Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (rad_lim.pow 2))
    simpa [e,scale,Function.comp_def] using (a.const_mul 12).add ((a.add (b.mul_const (Real.sqrt K))).const_mul (K^2+16))
  have h := scalar_upper_error (regular_V A hK) hf hc hlim (.of_forall fun t ↦ by
    have ht := (rad_pos t).le
    have ht' := rad_lt t
    have hb := pow_lt_one₀ ht ht' (by decide : 2≠0)
    have h₀ : avg (level A 0) (rad t^2) ≤ (1-rad t^2)*N := by
      apply (avg_mono (bdd_level A 0) (bdd_early N) (sq_nonneg _) hb ?_).trans
      · exact mul_le_mul_of_nonneg_left (mass_early_le N (sq_nonneg _) hb) (sub_nonneg.mpr hb.le)
      · intro n
        by_cases hn : n<N
        · simpa [early,hn] using (level_le A 0 n).2
        · have hp := (r_pos_iff A n).mpr (hA n (by omega))
          simp [level,early,hn,hp.ne']
    have h4 : 0≤avg (level A 4) (rad t^2) := mul_nonneg (sub_nonneg.mpr hb.le)
      (mass_nonneg (fun n ↦ (level_le A 4 n).1) (sq_nonneg _))
    have hh := upper_scale A h7 hK ht ht'
    dsimp [f,e,V,X]
    linarith only [hh,h₀,h4])
  rwa [show scalar f = _ from (scalar_sub ((regular.const 8).mul hx.sq) (regular.const 12)),scalar_mul 8 hx.sq,scalar_const] at h

lemma filtered_mean (A : Set ℕ) {H : ℕ} (hH : 0<H) {K : ℝ} (hK : ∀ n, (r A n:ℝ)≤K) :
    scalar (weightedEnergy A (mask H) 2) ≤ scalar (V A) - scalar (fun t ↦ (X A t^2)^2) := by
  let e (t : ℝ) := (1-(detR H (rad t))^2)*K^2
  have hd : Continuous (detR H) := by unfold detR; fun_prop
  have he : Continuous e := by exact (continuous_const.sub ((hd.comp rad_cont).pow 2)).mul_const _
  have hl : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((tendsto_const_nhds (x:=(1:ℝ))).sub ((det_lim hH).pow 2)).mul_const (K^2)
  have hx := (regular_X A hK).sq.sq
  have h := scalar_upper_error (regular_mask_Q A H hK) ((regular_V A hK).sub hx) he hl (.of_forall fun t ↦ by
    have hd0 : 0≤detR H (rad t) := sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg (rad_pos t).le j)
    have hd1 : detR H (rad t)≤1 := by
      calc _ ≤ ∑ _ ∈ range H, (H:ℝ)⁻¹ := sum_le_sum (fun j _ ↦ by
              simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (rad_pos t).le (rad_lt t).le (n:=j)) (inv_nonneg.mpr (Nat.cast_nonneg H)))
           _ = 1 := by simp [(Nat.cast_pos (α:=ℝ)).mpr hH |>.ne']
    have h0 := X_bd A hK t
    have hK0 := (Nat.cast_nonneg (r A 0)).trans (hK 0)
    have hs := pow_le_pow_left₀ h0.1 h0.2 2
    rw [Real.sq_sqrt hK0] at hs
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs 2)
      (sub_nonneg.mpr (pow_le_one₀ hd0 hd1 (n:=2)))
    dsimp [e]; nlinarith only [Q_upper A H hK t,hh])
  rwa [scalar_sub (regular_V A hK) hx] at h

end ETCap
