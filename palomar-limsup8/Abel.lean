module

public import Mathlib

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology Pointwise
noncomputable section
namespace ET749
open Classical in
/-- Ordered pairs of elements of A on the antidiagonal of n, including the diagonal. -/
def r (A : Set ℕ) (n : ℕ) : ℕ :=
  ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card

open Classical in
def ind (A : Set ℕ) (n : ℕ) : ℝ := if n ∈ A then 1 else 0

def Bdd (v : ℕ → ℝ) : Prop := ∃ K : ℝ, ∀ n, |v n| ≤ K

lemma bdd_ind (A : Set ℕ) : Bdd (ind A) := by
  refine ⟨1, fun n ↦ ?_⟩
  unfold ind
  split <;> norm_num

lemma Bdd.sub {u v : ℕ → ℝ} (h : Bdd u) (k : Bdd v) : Bdd (fun n ↦ u n - v n) := by
  obtain ⟨K,h⟩ := h
  obtain ⟨L,k⟩ := k
  exact ⟨K+L, fun n ↦ (abs_sub _ _).trans (add_le_add (h n) (k n))⟩

lemma Bdd.sq {v : ℕ → ℝ} (h : Bdd v) : Bdd (fun n ↦ v n ^ 2) := by
  obtain ⟨K,h⟩ := h
  exact ⟨K^2, fun n ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h _) _⟩

def mass (v : ℕ → ℝ) (t : ℝ) := ∑' n, v n * t ^ n

def avg (v : ℕ → ℝ) (t : ℝ) := (1-t) * mass v t

def gen (v : ℕ → ℝ) (z : ℂ) := ∑' n, (v n : ℂ) * z ^ n

lemma sum_norm_gen {v : ℕ → ℝ} (hv : Bdd v) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n ↦ ‖(v n : ℂ) * z^n‖) := by
  obtain ⟨K,hK⟩ := hv
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ ((summable_geometric_of_lt_one
    (norm_nonneg z) hz).mul_left K)
  intro n
  simpa [norm_mul, norm_pow, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (norm_nonneg z) n)

lemma sum_mass {v : ℕ → ℝ} (hv : Bdd v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Summable (fun n ↦ v n * t^n) := by
  obtain ⟨K,hK⟩ := hv
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one ht ht').mul_left K)
  intro n
  simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht] using
    mul_le_mul_of_nonneg_right (hK n) (pow_nonneg ht n)

lemma mass_nonneg {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mass v t := tsum_nonneg fun n ↦ mul_nonneg (hv n) (pow_nonneg ht n)

lemma avg_le {v : ℕ → ℝ} (hv : Bdd v) {K t : ℝ} (hK : ∀ n, v n ≤ K)
    (ht : 0 ≤ t) (ht' : t < 1) : avg v t ≤ K := by
  have h := (sum_mass hv ht ht').tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
    (hK n) (pow_nonneg ht n)) ((summable_geometric_of_lt_one ht ht').mul_left K)
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht ht'] at h
  unfold avg mass
  calc
    _ ≤ (1-t) * (K * (1-t)⁻¹) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = K := by field_simp

lemma r_coeff (A : Set ℕ) (n : ℕ) :
    (r A n : ℝ) = ∑ p ∈ antidiagonal n, ind A p.1 * ind A p.2 := by
  classical
  simp only [r, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro p _
  by_cases h : p.1 ∈ A <;> by_cases k : p.2 ∈ A <;> simp [ind,h,k]

lemma gen_sq (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    gen (ind A) z ^ 2 = gen (fun n ↦ (r A n : ℝ)) z := by
  unfold gen
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (sum_norm_gen (bdd_ind A) hz) (sum_norm_gen (bdd_ind A) hz)]
  apply tsum_congr
  intro n
  change _ = ((r A n : ℝ) : ℂ) * z^n
  rw [r_coeff, Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [Complex.ofReal_mul, ← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

lemma gen_real (v : ℕ → ℝ) (t : ℝ) : gen v (t : ℂ) = (mass v t : ℂ) := by
  simp [gen, mass, Complex.ofReal_tsum]

lemma mass_sq (A : Set ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    mass (ind A) t ^ 2 = mass (fun n ↦ (r A n : ℝ)) t := by
  have h := gen_sq A (z := (t : ℂ)) (by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using ht')
  rw [gen_real, gen_real] at h
  exact_mod_cast h

abbrev Torus := AddCircle (1 : ℝ)
abbrev haar : Measure Torus := AddCircle.haarAddCircle

def phase (x : Torus) : ℂ := fourier 1 x

lemma norm_phase (x : Torus) : ‖phase x‖ = 1 := Circle.norm_coe _

lemma phase_pow (x : Torus) (n : ℕ) : phase x ^ n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]; rfl

lemma continuous_gen_circle {v : ℕ → ℝ} (hv : Bdd v) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Continuous (fun x : Torus ↦ gen v (s * phase x)) := by
  obtain ⟨K,hK⟩ := hv
  apply continuous_tsum (u := fun n ↦ K * s^n)
  · intro n
    have h : Continuous phase := (fourier 1).continuous
    fun_prop
  · exact (summable_geometric_of_lt_one hs hs').mul_left _
  · intro n x
    simp [norm_pow, norm_phase, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (hK n) (pow_nonneg hs n)

private def extZ (v : ℕ → ℝ) (s : ℝ) : ℤ → ℂ
  | .ofNat n => (v n * s^n : ℝ)
  | .negSucc _ => 0

lemma parseval {v : ℕ → ℝ} (hv : Bdd v) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    (∫ x : Torus, ‖gen v (s * phase x)‖^2 ∂haar) = mass (fun n ↦ v n ^ 2) (s^2) := by
  let f : C(Torus, ℂ) := ⟨_, continuous_gen_circle hv hs hs'⟩
  have hcoeff : fourierCoeff f = extZ v s := by
    apply fourierCoeff_eq_of_hasSum
    intro x
    have hn := (sum_norm_gen hv (z := s * phase x) (by
      simpa [norm_mul, norm_phase, Real.norm_eq_abs, abs_of_nonneg hs] using hs')).of_norm.hasSum
    have hp : HasSum (fun n : ℕ ↦ fourier (n : ℤ) x • extZ v s (n : ℤ)) (f x) := by
      convert hn using 1
      funext n
      simp only [extZ, smul_eq_mul, mul_pow, ← phase_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
      rfl
    simpa using hp.of_nat_of_neg_add_one (f := fun m : ℤ ↦ fourier m x • extZ v s m)
      (m' := 0) (by
        change HasSum (fun n : ℕ ↦ fourier (Int.negSucc n) x • (0 : ℂ)) 0
        simp)
  have hp := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haar ℂ f)
  have hae := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haar f
  have heq : fourierCoeff (⇑(ContinuousMap.toLp (E := ℂ) 2 haar ℂ f)) = extZ v s :=
    (fourierCoeff_congr_ae hae).trans hcoeff
  rw [heq] at hp
  have hi := integral_congr_ae (hae.fun_comp (fun a : ℂ ↦ ‖a‖^2))
  simp only [Function.comp_apply] at hi
  rw [hi] at hp
  have hp' := hp.nat_add_neg_add_one
  change HasSum (fun n : ℕ ↦ ‖((v n * s^n : ℝ) : ℂ)‖^2 + ‖(0:ℂ)‖^2) _ at hp'
  simpa [f, mass, Real.norm_eq_abs, sq_abs, mul_pow, abs_of_nonneg hs,
    ← pow_mul, Nat.mul_comm] using hp'.tsum_eq.symm

end ET749
