module

public import Abel

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace ET749
set_option backward.isDefEq.respectTransparency false

lemma cint {f : Torus → ℝ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_sq_bound {f : Torus → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂haar)^2 ≤ ∫ x, f x ^ 2 ∂haar := by
  let m := ∫ x, f x ∂haar
  have hn := integral_nonneg (μ := haar) (f := fun x ↦ (f x - m)^2) (fun _ ↦ sq_nonneg _)
  simp_rw [sub_sq] at hn
  rw [integral_add (cint (by fun_prop)) (integrable_const _),
    integral_sub (cint (by fun_prop)) (cint (by fun_prop))] at hn
  simp [integral_mul_const, integral_const_mul, m] at hn
  linarith

def scale (s : ℝ) := Real.sqrt (1-s^2)

lemma scale_sq {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : scale s ^ 2 = 1-s^2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (1-s), mul_pos (sub_pos.mpr hs') (by linarith : 0 < 1+s)])

lemma scale_lim {s : ℕ → ℝ} (h : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ scale (s k)) atTop (𝓝 0) := by
  simpa [scale] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub (h.pow 2)).sqrt

variable {q : ℕ} [NeZero q]

lemma gen_period {P : ZMod q → ℝ} {z : ℂ} (hz : ‖z‖ < 1) :
    gen (fun n ↦ P n) z = (∑ j : ZMod q, (P j : ℂ) * z^j.val) / (1-z^q) := by
  have hb : Bdd (fun n : ℕ ↦ P n) :=
    ⟨∑ j, |P j|, fun n ↦ single_le_sum (f := fun j ↦ |P j|) (fun _ _ ↦ abs_nonneg _) (mem_univ (n : ZMod q))⟩
  rw [gen, Nat.sumByResidueClasses (sum_norm_gen hb hz).of_norm q, sum_div]
  apply sum_congr rfl
  intro j _
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, CharP.cast_eq_zero,
    zero_mul, add_zero, pow_add, pow_mul, ← mul_assoc, tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (NeZero.ne q))]
  ring

def kernel (P : ZMod q → ℝ) (s : ℝ) (x : Torus) : ℝ :=
  scale s * ‖gen (fun n ↦ P n) (s * phase x)‖

lemma periodic_error {P : ℕ → ZMod q → ℝ} {K : ℝ} (hK : ∀ k j, |P k j| ≤ K)
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs' : ∀ k, s k < 1)
    (hl : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ ∫ x, kernel (P k) (s k) x ∂haar) atTop (𝓝 0) := by
  have hb (k) : Bdd (fun n : ℕ ↦ P k n) := ⟨K, fun n ↦ hK k n⟩
  have hc k : Continuous (kernel (P k) (s k)) :=
    continuous_const.mul (continuous_gen_circle (hb k) (hs k) (hs' k)).norm
  have hn k x : 0 ≤ kernel (P k) (s k) x :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h2 k : (∫ x, kernel (P k) (s k) x ^ 2 ∂haar) ≤ K^2 := by
    simp only [kernel, mul_pow, integral_const_mul, parseval (hb k) (hs k) (hs' k),
      scale_sq (hs k) (hs' k)]
    exact avg_le (hb k).sq (fun n ↦ by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hK k (n : ZMod q)) 2)
      (sq_nonneg _) (pow_lt_one₀ (hs k) (hs' k) (by decide))
  have ha : ∀ᵐ x : Torus ∂haar, Tendsto (fun k ↦ kernel (P k) (s k) x) atTop (𝓝 0) := by
    have he := (AddCircle.finite_torsion (1 : ℝ) (n := q) (Nat.pos_of_ne_zero (NeZero.ne q))).measure_zero haar
    have hne : ∀ᵐ x : Torus ∂haar, q • x ≠ 0 := by simpa [ae_iff] using he
    filter_upwards [hne] with x hx
    have hroot : 1 - phase x ^ q ≠ 0 := by
      intro heq
      have heq' : phase x ^ q = 1 := by linear_combination -heq
      rw [phase_pow] at heq'
      apply hx
      apply AddCircle.injective_toCircle one_ne_zero
      apply Subtype.ext
      simpa only [fourier_apply, natCast_zsmul, AddCircle.toCircle_zero, OneMemClass.coe_one] using heq'
    have hlim : Tendsto (fun k ↦ (s k : ℂ) * phase x) atTop (𝓝 (phase x)) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).mul_const (phase x)
    have hden := ((tendsto_const_nhds (x := (1:ℂ))).sub (hlim.pow q)).norm
    have hsmall : Tendsto (fun k ↦ scale (s k) * ((q:ℝ)*K) / ‖1 - ((s k : ℂ)*phase x)^q‖)
        atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_mul, zero_div] using ((scale_lim hl).mul_const ((q:ℝ)*K)).div hden (norm_ne_zero_iff.mpr hroot)
    apply squeeze_zero (fun k ↦ hn k x) _ hsmall
    intro k
    have hz : ‖(s k : ℂ) * phase x‖ < 1 := by
      simpa [norm_mul, norm_phase, Real.norm_eq_abs, abs_of_nonneg (hs k)] using hs' k
    rw [kernel, gen_period hz, norm_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ ∑ j : ZMod q, ‖(P k j : ℂ) * ((s k : ℂ) * phase x)^j.val‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ZMod q, K := sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans (hK k j)
      _ = (q:ℝ)*K := by simp
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let B := (K^2 + 1) / (ε/2)
  have hB : 0 < B := div_pos (by positivity) (by linarith)
  have hclip : Tendsto (fun k ↦ ∫ x, min (kernel (P k) (s k) x) B ∂haar) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := haar) (fun _ ↦ B)
      (F := fun k x ↦ min (kernel (P k) (s k) x) B) (f := fun _ ↦ (0:ℝ))
      (fun k ↦ ((hc k).min continuous_const).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn k x) hB.le)]; exact min_le_right ..)
      (ha.mono fun x hx ↦ by simpa [min_eq_left hB.le] using hx.min (tendsto_const_nhds (x := B)))
    simpa using H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hclip.eventually_lt_const (show 0 < ε/2 by linarith))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle := integral_mono (cint (hc k))
    (cint (((hc k).min continuous_const).add (((hc k).pow 2).div_const B)))
    (fun x ↦ show kernel (P k) (s k) x ≤ min (kernel (P k) (s k) x) B +
        kernel (P k) (s k) x ^ 2 / B by
      rcases le_total (kernel (P k) (s k) x) B with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hB.le)
      · rw [min_eq_right h]; apply (le_add_of_nonneg_left hB.le : _ ≤ B + _).trans'
        apply (le_div_iff₀ hB).mpr
        nlinarith [mul_nonneg (hn k x) (sub_nonneg.mpr h)])
  simp only [Pi.add_apply, Pi.pow_apply] at hle
  rw [integral_add (f := fun x ↦ min (kernel (P k) (s k) x) B)
    (g := fun x ↦ kernel (P k) (s k) x ^ 2 / B) (cint ((hc k).min continuous_const))
    (cint (((hc k).pow 2).div_const B)),
    integral_div] at hle
  have hsmall : (∫ x, kernel (P k) (s k) x ^ 2 ∂haar) / B ≤ ε/2 := by
    apply (div_le_iff₀ hB).mpr
    calc
      _ ≤ K^2 := h2 k
      _ ≤ ε/2 * B := by dsimp [B]; field_simp; nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hn k))]
  linarith [hN k hk]

lemma gen_sub {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) {z : ℂ} (hz : ‖z‖ < 1) :
    gen (fun n ↦ u n - v n) z = gen u z - gen v z := by
  simp only [gen, Complex.ofReal_sub, sub_mul]
  exact (sum_norm_gen hu hz).of_norm.tsum_sub (sum_norm_gen hv hz).of_norm

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
/-- The diagonal term of the Fourier argument, with a finite-scale error.
The center can be any real periodic sequence, including a scale-dependent center. -/
theorem variance_scale (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    (P : ZMod q → ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    scale s * mass (ind A) (s^2) ≤
      Real.sqrt (avg (fun n ↦ ((r A n : ℝ) - P n)^2) (s^2)) + ∫ x, kernel P s x ∂haar := by
  let R (n : ℕ) : ℝ := r A n
  let p (n : ℕ) := P (n : ZMod q)
  have hr : Bdd R := ⟨K, fun n ↦ by simpa [R] using hK n⟩
  have hp : Bdd p := ⟨∑ j, |P j|, fun n ↦ single_le_sum (f := fun j ↦ |P j|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ (n : ZMod q))⟩
  let d (n : ℕ) := R n - p n
  have hd : Bdd d := hr.sub hp
  let v (x : Torus) := ‖gen d (s * phase x)‖
  let g (x : Torus) := ‖gen p (s * phase x)‖
  have hv : Continuous v := (continuous_gen_circle hd hs hs').norm
  have hg : Continuous g := (continuous_gen_circle hp hs hs').norm
  have hle (x : Torus) : ‖gen (ind A) (s * phase x)‖^2 ≤ v x + g x := by
    have hz : ‖(s : ℂ) * phase x‖ < 1 := by
      simpa [norm_mul,norm_phase,Real.norm_eq_abs,abs_of_nonneg hs] using hs'
    rw [← norm_pow, gen_sq A hz]
    change ‖gen R _‖ ≤ ‖gen (fun n ↦ R n - p n) _‖ + _
    rw [gen_sub hr hp hz]
    exact norm_le_norm_sub_add (gen R _) (gen p _)
  have h := integral_mono (f := fun x : Torus ↦ ‖gen (ind A) (s * phase x)‖^2)
    (g := fun x ↦ v x + g x)
    (cint ((continuous_gen_circle (bdd_ind A) hs hs').norm.pow 2)) (cint (hv.add hg)) hle
  change (∫ x : Torus, ‖gen (ind A) (s * phase x)‖^2 ∂haar) ≤ ∫ x, v x + g x ∂haar at h
  rw [parseval (bdd_ind A) hs hs', integral_add (f := v) (g := g) (cint hv) (cint hg)] at h
  have hind : (fun n ↦ ind A n ^ 2) = ind A := by
    funext n; unfold ind; split <;> norm_num
  rw [hind] at h
  have hcs := integral_sq_bound hv
  change (∫ x, v x ∂haar)^2 ≤ ∫ x : Torus, ‖gen d (s * phase x)‖^2 ∂haar at hcs
  rw [parseval hd hs hs'] at hcs
  have hcs' : scale s * (∫ x, v x ∂haar) ≤ Real.sqrt (avg (fun n ↦ d n^2) (s^2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, scale_sq hs hs']
    exact mul_le_mul_of_nonneg_left hcs (by rw [← scale_sq hs hs']; positivity)
  change _ ≤ Real.sqrt (avg (fun n ↦ d n^2) (s^2)) + ∫ x, scale s * g x ∂haar
  rw [integral_const_mul]
  calc
    _ ≤ scale s * ((∫ x, v x ∂haar) + ∫ x, g x ∂haar) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_add]; linarith

end ET749
