module

public import Levels
public import Moments

@[expose] public section

open Finset Filter
open scoped Topology Pointwise
noncomputable section
namespace ET749

lemma Bdd.add {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) : Bdd (fun n ↦ u n + v n) := by
  obtain ⟨K,hK⟩ := hu
  obtain ⟨L,hL⟩ := hv
  exact ⟨K+L,fun n ↦ (abs_add_le _ _).trans (add_le_add (hK n) (hL n))⟩

lemma avg_mono {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (h : ∀ n, u n ≤ v n) : avg u t ≤ avg v t :=
  mul_le_mul_of_nonneg_left ((sum_mass hu ht ht').tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_right (h n) (pow_nonneg ht _)) (sum_mass hv ht ht')) (by linarith)

lemma avg_add {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    avg (fun n ↦ u n+v n) t = avg u t + avg v t := by
  simp only [avg,mass,add_mul,(sum_mass hu ht ht').tsum_add (sum_mass hv ht ht'),mul_add]

lemma avg_mul_left (c : ℝ) (u : ℕ → ℝ) (t : ℝ) : avg (fun n ↦ c*u n) t = c*avg u t := by
  simp only [avg,mass,mul_assoc,tsum_mul_left]
  ring

lemma avg_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : avg (fun _ ↦ c) t = c := by
  rw [avg,mass,tsum_mul_left,tsum_geometric_of_lt_one ht ht']; field_simp

lemma bdd_level (A : Set ℕ) (j : ℕ) : Bdd (level A j) :=
  ⟨1,fun n ↦ by rw [abs_of_nonneg (level_le A j n).1]; exact (level_le A j n).2⟩

lemma bdd_early (N : ℕ) : Bdd (early N) := ⟨1,fun n ↦ by unfold early; split <;> norm_num⟩

lemma bdd_diag (A : Set ℕ) : Bdd (diag A) := ⟨1,fun n ↦ by
  rcases diag_cases A n with h | h <;> rw [h] <;> norm_num⟩

lemma normalized_mass_le (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Real.sqrt (1-t) * mass (ind A) t ≤ Real.sqrt K := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht'.le),mass_sq A ht ht']
  exact avg_le ⟨K, fun n ↦ by simpa using hK n⟩ hK ht ht'

lemma diag_small (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    avg (diag A) t ≤ Real.sqrt (1-t) * Real.sqrt K := by
  have h := normalized_mass_le A hK ht ht'
  have hmass : mass (ind A) (t^2) ≤ mass (ind A) t := by
    apply (sum_mass (bdd_ind A) (sq_nonneg _) (pow_lt_one₀ ht ht' (by decide))).tsum_le_tsum
      _ (sum_mass (bdd_ind A) ht ht')
    intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht'.le)] : t^2 ≤ t) n) (ind_nonneg A n)
  rw [avg,mass_diag]
  calc
    _ ≤ (1-t) * mass (ind A) t := mul_le_mul_of_nonneg_left hmass (by linarith)
    _ = Real.sqrt (1-t) * (Real.sqrt (1-t) * mass (ind A) t) := by
      rw [← mul_assoc,Real.mul_self_sqrt (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- Equation (2) at finite radius, with the level 4 term retained and all errors explicit. -/
lemma upper_scale (A : Set ℕ) {N : ℕ} (hN : ∀ n ≥ N, r A n ≤ 7)
    {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    moment A s + 4*avg (level A 4) (s^2) ≤
      8*total A s ^ 2 - 12 + 12*avg (level A 0) (s^2) +
      (K^2+16)*((1-s^2)*N + scale s * Real.sqrt K) := by
  let R (n : ℕ) : ℝ := r A n
  have hr : Bdd R := ⟨K,fun n ↦ by simpa [R] using hK n⟩
  let t := s^2
  have ht : 0 ≤ t := sq_nonneg _
  have ht' : t < 1 := pow_lt_one₀ hs hs' (by decide)
  have h4 := (Bdd.const 4).mul (bdd_level A 4)
  have h8 := (Bdd.const 8).mul hr
  have hc₁ := h8.add (Bdd.const (-12))
  have h12 := (Bdd.const 12).mul (bdd_level A 0)
  have hc₂ := hc₁.add h12
  have herr := (Bdd.const (K^2+16)).mul ((bdd_early N).add (bdd_diag A))
  have h := avg_mono (hr.sq.add h4) (hc₂.add herr) ht ht'
    (fun n ↦ by simpa only [sub_eq_add_neg] using level_bound A hN hK n)
  rw [avg_add hr.sq h4 ht ht',avg_add hc₂ herr ht ht',
    avg_add hc₁ h12 ht ht',avg_add h8 (Bdd.const (-12)) ht ht',
    avg_mul_left,avg_mul_left,avg_const _ ht ht',avg_mul_left,avg_mul_left,
    avg_add (bdd_early N) (bdd_diag A) ht ht'] at h
  have he : avg (early N) t ≤ (1-t)*N :=
    mul_le_mul_of_nonneg_left (mass_early_le N ht ht') (by linarith)
  have hd := diag_small A hK ht ht'
  rw [total_sq A hs hs']
  change avg (fun n ↦ R n^2) t + _ ≤ 8 * avg R t - 12 + _ + (K^2+16)*_
  apply h.trans
  have hc := mul_le_mul_of_nonneg_left (add_le_add he hd) (by positivity : 0 ≤ K^2+16)
  dsimp only [t,scale] at *
  linarith

lemma upper_mod4 (A : Set ℕ) {N : ℕ} (hN : ∀ n ≥ N, r A n ≤ 7)
    {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hs' : ∀ k, s k < 1) (hl : Tendsto s atTop (𝓝 1)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k,
      moment A (s k) + 4*avg (level A 4) (s k^2) ≤
        8*total A (s k)^2-12+12*avg (level A 0) (s k^2)+e k := by
  refine ⟨_, ?_, fun k ↦ upper_scale A hN hK (hs k) (hs' k)⟩
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (hl.pow 2)).mul_const (N:ℝ)).add
    ((scale_lim hl).mul_const (Real.sqrt K))
  simpa using h.const_mul (K^2+16)

lemma cofinite_holes (A : Set ℕ) (hA : ∀ᶠ n in atTop, n ∈ A+A)
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs' : ∀ k, s k < 1) (hl : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ avg (level A 0) (s k^2)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  apply squeeze_zero
    (fun k ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hs k) (hs' k).le))
      (mass_nonneg (fun n ↦ (level_le A 0 n).1) (sq_nonneg _)))
    (g := fun k ↦ (1-s k^2)*N)
  · intro k
    have ht := pow_lt_one₀ (hs k) (hs' k) (by decide : 2 ≠ 0)
    apply (avg_mono (bdd_level A 0) (bdd_early N) (sq_nonneg _) ht _).trans
    · exact mul_le_mul_of_nonneg_left (mass_early_le N (sq_nonneg _) ht) (by linarith)
    · intro n
      by_cases h : n < N
      · simpa [early,h] using (level_le A 0 n).2
      · have hn := (r_pos_iff A n).mpr (hN n (by omega))
        simp [level,early,h,hn.ne']
  · simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub (hl.pow 2)).mul_const (N:ℝ))

end ET749
