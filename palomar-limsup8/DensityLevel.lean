module

public import SparseWindows
public import CapMean

@[expose] public section

open ET749 ETWave ETRadial ETMean ETCap Finset Filter Set
open scoped Topology Pointwise
noncomputable section
namespace ETDensity

def exceptional (A : Set ℕ) := {n | 8 ≤ r A n}

/-- Away from the finite prefix and the diagonal, the low values are 2, 4, 6;
above 7 the quadratic excess is bounded by its value at K. -/
lemma level_excess (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n:ℝ) ≤ K) (n : ℕ) :
    (r A n:ℝ)^2 ≤ 8*(r A n:ℝ)-12 +
      (K^2+16)*(early N n + diag A n) + (K-2)*(K-6)*ind (exceptional A) n := by
  have hr : 0 ≤ (r A n:ℝ) := Nat.cast_nonneg _
  have hD : 0 ≤ (K-2)*(K-6) := mul_nonneg (by linarith) (by linarith)
  have hdi : 0 ≤ diag A n := by rcases diag_cases A n with h | h <;> rw [h] <;> norm_num
  have hpre : 0 ≤ early N n := by unfold early; split <;> norm_num
  by_cases he : 8 ≤ r A n
  · have hr' : (8:ℝ) ≤ r A n := by exact_mod_cast he
    have hm := mul_nonneg (sub_nonneg.mpr (hK n)) (show 0 ≤ K+r A n-8 by linarith)
    simp [ind,exceptional,he]
    nlinarith only [hm,mul_nonneg (by positivity : 0 ≤ K^2+16) (add_nonneg hpre hdi)]
  simp [ind,exceptional,he]
  have hs := pow_le_pow_left₀ hr (hK n) 2
  by_cases hn : n < N
  · rw [early,ite_eq_left hn]
    nlinarith only [hs,hr,mul_nonneg (by positivity : 0 ≤ K^2+16) hdi]
  rw [early,ite_eq_right hn,zero_add]
  rcases diag_cases A n with hd | hd
  · rw [hd,mul_zero,add_zero]
    have hp := (r_pos_iff A n).mpr (hA n (by omega))
    obtain ⟨m,hm⟩ := even_r_of_no_diag hd
    have hm₀ : 1 ≤ m := by omega
    have hm₁ : m ≤ 3 := by omega
    interval_cases m <;> norm_num [hm]
  · rw [hd,mul_one]; linarith

def prefixError (N : ℕ) (K t : ℝ) :=
  (K^2+16)*((1-rad t^2)*N + scale (rad t)*Real.sqrt K)

lemma prefixError_lim (N : ℕ) (K : ℝ) : Tendsto (prefixError N K) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (rad_lim.pow 2)
  unfold prefixError
  simpa [scale,Function.comp_def] using
    ((h.mul_const (N:ℝ)).add (h.sqrt.mul_const (Real.sqrt K))).const_mul (K^2+16)

lemma upper_exceptional (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n:ℝ) ≤ K) (t : ℝ) :
    V A t ≤ 8*X A t^2-12 + prefixError N K t +
      (K-2)*(K-6)*avg (ind (exceptional A)) (rad t^2) := by
  let q := rad t^2
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q < 1 := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)
  let R (n : ℕ) : ℝ := r A n
  have hb : Bdd R := ⟨K,fun n ↦ by simpa [R] using hK n⟩
  have hb₁ := (Bdd.const 8).mul hb
  have hb₂ := hb₁.add (Bdd.const (-12))
  have hb₃ := (Bdd.const (K^2+16)).mul ((bdd_early N).add (bdd_diag A))
  have hb₄ := (Bdd.const ((K-2)*(K-6))).mul (bdd_ind (exceptional A))
  have hh := avg_mono hb.sq ((hb₂.add hb₃).add hb₄) hq hq' (fun n ↦ by
    simpa only [sub_eq_add_neg] using level_excess A hA hK₀ hK n)
  rw [avg_add (hb₂.add hb₃) hb₄ hq hq', avg_add hb₂ hb₃ hq hq',
    avg_add hb₁ (Bdd.const (-12)) hq hq', avg_mul_left,avg_const _ hq hq',
    avg_mul_left,avg_add (bdd_early N) (bdd_diag A) hq hq',avg_mul_left] at hh
  have he : avg (early N) q ≤ (1-q)*N :=
    mul_le_mul_of_nonneg_left (mass_early_le N hq hq') (by linarith)
  have hd := diag_small A hK hq hq'
  rw [X,total_sq A (rad_pos t).le (rad_lt t)]
  change avg (fun n ↦ R n^2) q ≤ _
  refine hh.trans ?_
  dsimp only [prefixError,scale,q] at *
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he hd) (by positivity : 0 ≤ K^2+16)]

set_option linter.concreteInstances false in
lemma level_mean_sparse [Windows] (A : Set ℕ) {N : ℕ} (hA : ∀ n ≥ N, n ∈ A+A)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (r A n:ℝ) ≤ K)
    (he : ∀ k, ∀ t ∈ cell k, avg (ind (exceptional A)) (rad t^2) ≤ windowError k) :
    scalar (V A) ≤ 8*scalar (fun t ↦ X A t^2)-12 := by
  let g (t : ℝ) := 8*X A t^2-12
  have hx := (regular_X A hK).sq
  have hg : regular g := ((regular.const 8).mul hx).sub (regular.const 12)
  have hD : 0 ≤ (K-2)*(K-6) := mul_nonneg (by linarith) (by linarith)
  have hlim : Tendsto (fun k ↦ (K-2)*(K-6)*windowError k) atTop (𝓝 0) := by
    simpa using windowError_lim.const_mul ((K-2)*(K-6))
  have h : scalar (V A) ≤ scalar g := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨a,ha⟩ := eventually_atTop.mp ((prefixError_lim N K).eventually_lt_const
      (show 0 < ε/2 by positivity))
    have hh := mean_mono (regular_V A hK).good (hg.add (regular.const ε)).good (by
      filter_upwards [bot_atTop.eventually_ge_atTop a,
        hlim.eventually_lt_const (show 0 < ε/2 by positivity)] with k hk he' t ht
      have h₁ := ha t (hk.trans ht.1)
      have h₂ := mul_le_mul_of_nonneg_left (he k t ht) hD
      change V A t ≤ 8*X A t^2-12+ε
      linarith only [upper_exceptional A hA hK₀ hK t,h₁,h₂,he'])
    change scalar (V A) ≤ scalar (fun t ↦ g t + ε) at hh
    rwa [scalar_add hg (regular.const ε),scalar_const] at hh
  change scalar (V A) ≤ scalar (fun t ↦ 8*X A t^2-12) at h
  rwa [scalar_sub ((regular.const 8).mul hx) (regular.const 12),scalar_mul 8 hx,scalar_const] at h

end ETDensity
