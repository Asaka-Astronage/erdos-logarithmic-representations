module

public import DiskWave
public import Upper
public import CircleState

@[expose] public section
open ET749 ETMean ETCircle ETWave Filter Set Finset MeasureTheory
open scoped Topology Pointwise
noncomputable section
namespace ETRadial

def rad (t : ℝ) := Real.exp (-rate t/2)
lemma rad_pos (t : ℝ) : 0<rad t := Real.exp_pos _
lemma rad_lt (t : ℝ) : rad t<1 := Real.exp_lt_one_iff.mpr (by have:=Real.exp_pos (-t); dsimp [rate]; linarith)
lemma rate_lim : Tendsto rate atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
lemma rad_lim : Tendsto rad atTop (𝓝 1) := by
  change Tendsto (fun t ↦ Real.exp (-rate t/2)) atTop (𝓝 1)
  simpa [rad,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (rate_lim.neg.div_const 2))
lemma rad_cont : Continuous rad := by unfold rad rate; fun_prop
lemma rad_sq (t : ℝ) : rad t^2=Real.exp (-rate t) := by
  rw [rad,← Real.exp_nat_mul]
  congr 1
  push_cast; ring

def X (A : Set ℕ) (t : ℝ) := total A (rad t)
def V (A : Set ℕ) (t : ℝ) := moment A (rad t)

lemma X_bd (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) (t : ℝ) :
    0 ≤ X A t ∧ X A t ≤ Real.sqrt K := by
  refine ⟨total_nonneg .., Real.le_sqrt_of_sq_le ?_⟩
  rw [X,total_sq A (rad_pos t).le (rad_lt t)]
  exact avg_le ⟨K,fun n ↦ by simpa using hK n⟩ hK (sq_nonneg _) (pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide))

lemma V_bd (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K) (t : ℝ) :
    0 ≤ V A t ∧ V A t ≤ K^2 := by
  have hR : Bdd (fun n ↦ (r A n:ℝ)) := ⟨K,fun n ↦ by simpa using hK n⟩
  have hs := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide : 2≠0)
  refine ⟨mul_nonneg (sub_nonneg.mpr hs.le) (mass_nonneg (fun n ↦ sq_nonneg _) (sq_nonneg _)),?_⟩
  exact avg_le hR.sq (fun n ↦ pow_le_pow_left₀ (by positivity) (hK n) 2) (sq_nonneg _) hs

lemma lower_point {A : Set ℕ} {N : ℕ} (hc : ∀ n≥N, n∈A+A) (n : ℕ) :
    2-2*early N n-2*diag A n ≤ (r A n:ℝ) := by
  have h0 : (0:ℝ)≤r A n := by positivity
  rcases lt_or_ge n N with he|he
  · rcases diag_cases A n with h|h <;> simp [early,he,h] <;> linarith
  have hp := (r_pos_iff A n).mpr (hc n he)
  rw [early,ite_eq_right (not_lt.mpr he)]
  rcases diag_cases A n with h|h
  · obtain ⟨j,hj⟩ := even_r_of_no_diag h
    rw [h]; simp only [mul_zero,sub_zero]
    exact_mod_cast (show 2 ≤ r A n by omega)
  · simp [h]

lemma X_tail_below (A : Set ℕ) {N : ℕ} (hc : ∀ n≥N, n∈A+A) {K : ℝ}
    (hK : ∀ n, (r A n:ℝ)≤K) {u : ℝ} (hu : u^2 < 2) : ∀ᶠ t : ℝ in atTop, u≤X A t := by
  let e (t : ℝ) := (1-rad t^2)*N + scale (rad t)*Real.sqrt K
  have hscale : Tendsto (fun t ↦ scale (rad t)) atTop (𝓝 0) := by
    simpa [scale,Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (rad_lim.pow 2)))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((((tendsto_const_nhds (x:=(1:ℝ))).sub (rad_lim.pow 2)).mul_const (N:ℝ )).add
      (hscale.mul_const (Real.sqrt K)))
  filter_upwards [he.eventually_lt_const (show 0 < (2-u^2)/2 by linarith)] with t ht
  let b := rad t^2
  have hb : 0≤b := sq_nonneg _
  have hb' : b<1 := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)
  have hr : Bdd (fun n ↦ (r A n:ℝ)) := ⟨K,fun n ↦ by simpa using hK n⟩
  have h₁ := (Bdd.const (-2)).mul (bdd_early N)
  have h₂ := (Bdd.const (-2)).mul (bdd_diag A)
  have hh := avg_mono (((Bdd.const 2).add h₁).add h₂) hr hb hb' (fun n ↦ by
    linarith only [lower_point hc n])
  rw [avg_add ((Bdd.const 2).add h₁) h₂ hb hb',avg_add (Bdd.const 2) h₁ hb hb',
    avg_const 2 hb hb',avg_mul_left,avg_mul_left] at hh
  have h₃ : avg (early N) b ≤ (1-b)*N := mul_le_mul_of_nonneg_left (mass_early_le N hb hb') (by linarith)
  have h₄ := diag_small A hK hb hb'
  have h₅ := total_sq A (rad_pos t).le (rad_lt t)
  dsimp [e,scale] at ht
  change u≤total A (rad t)
  dsimp only [b] at *
  have h₆ := total_nonneg A (rad t)
  by_contra! H
  nlinarith only [hh,h₃,h₄,h₅,ht,H,h₆, mul_pos (sub_pos.mpr H) (show 0<u+total A (rad t) by linarith)]

lemma X_tail (A : Set ℕ) {N : ℕ} (hc : ∀ n≥N, n∈A+A) {K : ℝ}
    (hK : ∀ n, (r A n:ℝ)≤K) : ∀ᶠ t : ℝ in atTop, 1≤X A t :=
  X_tail_below A hc hK (by norm_num)

end ETRadial
