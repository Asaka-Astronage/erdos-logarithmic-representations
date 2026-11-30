module

public import Variance
public import Residues

@[expose] public section

open Finset Filter
open scoped Topology
noncomputable section
namespace ET749

def weight (A : Set ℕ) (s : ℝ) (j : Q) := scale s * mass (part (ind A) j) (s^2)
def total (A : Set ℕ) (s : ℝ) := scale s * mass (ind A) (s^2)
def moment (A : Set ℕ) (s : ℝ) := avg (fun n ↦ (r A n : ℝ)^2) (s^2)
def prob (s : ℝ) (j : Q) := avg (part (fun _ ↦ 1) j) (s^2)

lemma total_eq (A : Set ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    total A s = ∑ j, weight A s j := by
  rw [total, total_mass (q := 4) _ (bdd_ind A) (sq_nonneg _) (pow_lt_one₀ hs hs' (by decide)),mul_sum]
  rfl

lemma ind_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ ind A n := by unfold ind; split <;> norm_num

lemma weight_nonneg (A : Set ℕ) (s : ℝ) (j : Q) : 0 ≤ weight A s j :=
  mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg (fun n ↦ by unfold part; split <;> simp [ind_nonneg]) (sq_nonneg _))

lemma total_nonneg (A : Set ℕ) (s : ℝ) : 0 ≤ total A s :=
  mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg (ind_nonneg _) (sq_nonneg _))

lemma total_sq (A : Set ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    total A s ^ 2 = avg (fun n ↦ (r A n : ℝ)) (s^2) := by
  rw [total,mul_pow,scale_sq hs hs',mass_sq A (sq_nonneg _) (pow_lt_one₀ hs hs' (by decide)),avg]

lemma cyc_weight (A : Set ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (j : Q) :
    cyc (weight A s) j = avg (part (fun n ↦ (r A n : ℝ)) j) (s^2) := by
  rw [avg,← mass_parts_sq A j (sq_nonneg _) (pow_lt_one₀ hs hs' (by decide)), ← scale_sq hs hs']
  unfold cyc weight
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

lemma cyc_bounds (A : Set ℕ) {K s : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    (hs : 0 ≤ s) (hs' : s < 1) (j : Q) : 0 ≤ cyc (weight A s) j ∧ cyc (weight A s) j ≤ K := by
  constructor
  · exact sum_nonneg fun i _ ↦ mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  · rw [cyc_weight A hs hs']
    have hb : Bdd (fun n ↦ (r A n : ℝ)) := ⟨K, fun n ↦ by simpa using hK n⟩
    apply avg_le (hb.part j) _ (sq_nonneg _) (pow_lt_one₀ hs hs' (by decide))
    intro n
    unfold part
    split
    · exact hK n
    · exact (Nat.cast_nonneg _).trans (hK n)

lemma prob_lim {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs' : ∀ k, s k < 1)
    (hl : Tendsto s atTop (𝓝 1)) (j : Q) :
    Tendsto (fun k ↦ prob (s k) j) atTop (𝓝 (1/4)) := by
  have hp k := class_probability j (sq_nonneg (s k)) (pow_lt_one₀ (hs k) (hs' k) (by decide : 2 ≠ 0))
  simp only [prob,hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have ht : Tendsto (fun k ↦ s k ^ 2) atTop (𝓝 1) := by simpa using hl.pow 2
  convert (ht.pow j.val).div (((tendsto_const_nhds (x := (1:ℝ))).add ht).add
    (ht.pow 2) |>.add (ht.pow 3)) (by norm_num) using 1
  norm_num

/-- Lemma 1 for q=4 and H=0 along every sequence of radii. In unnormalized
coordinates, 4 times the sum of the squared cyclic convolution equals μ²(1+J₄). -/
theorem variance_mod4 (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs' : ∀ k, s k < 1) (hl : Tendsto s atTop (𝓝 1)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k,
      total A (s k)^2 + 4 * ∑ j, cyc (weight A (s k)) j ^ 2 ≤ moment A (s k) + e k := by
  let C k := cyc (weight A (s k))
  let P k (j : Q) := 4 * C k j
  let E k := ∫ x, kernel (P k) (s k) x ∂haar
  let W k := ∑ j : Q, |prob (s k) j - 1/4|
  have hc k j : 0 ≤ C k j ∧ C k j ≤ K := cyc_bounds A hK (hs k) (hs' k) j
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK 0)
  have hP k j : |P k j| ≤ 4*K := by
    have hp : 0 ≤ P k j := mul_nonneg (by norm_num) (hc k j).1
    rw [abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hc k j).2 (by norm_num)
  have hE : Tendsto E atTop (𝓝 0) := periodic_error hP hs hs' hl
  have hW : Tendsto W atTop (𝓝 0) := by
    have hj (j : Q) := ((prob_lim hs hs' hl j).sub_const (1/4)).abs
    simpa [W] using tendsto_finsetSum univ (fun j _ ↦ hj j)
  refine ⟨fun k ↦ 2 * Real.sqrt K * E k + 16*K^2 * W k,
    by simpa using (hE.const_mul (2*Real.sqrt K)).add (hW.const_mul (16*K^2)), ?_⟩
  intro k
  let a := total A (s k)
  let V := avg (fun n ↦ ((r A n : ℝ)-P k n)^2) (s k ^ 2)
  have hV : 0 ≤ V := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hs k) (hs' k).le))
    (mass_nonneg (fun _ ↦ sq_nonneg _) (sq_nonneg _))
  have h := variance_scale A hK (P k) (hs k) (hs' k)
  change a ≤ Real.sqrt V + E k at h
  have hE0 : 0 ≤ E k := MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have ha : a ≤ Real.sqrt K := by
    apply Real.le_sqrt_of_sq_le
    rw [show a^2 = _ from total_sq A (hs k) (hs' k)]
    exact avg_le ⟨K,fun n ↦ by simpa using hK n⟩ hK (sq_nonneg _) (pow_lt_one₀ (hs k) (hs' k) (by decide))
  have hsq : a^2 ≤ V + 2*Real.sqrt K * E k := by
    rcases le_total a (Real.sqrt V) with hle | hle
    · have hp := pow_le_pow_left₀ (total_nonneg A _) hle 2
      rw [Real.sq_sqrt hV] at hp
      nlinarith [mul_nonneg (Real.sqrt_nonneg K) hE0]
    · have hp := mul_le_mul (show a-Real.sqrt V ≤ E k by linarith)
        (show a+Real.sqrt V ≤ 2*Real.sqrt K by linarith) (add_nonneg (total_nonneg A _) (Real.sqrt_nonneg V)) hE0
      nlinarith [Real.sq_sqrt hV]
  have hv := centered_avg A hK (P k) (sq_nonneg (s k)) (pow_lt_one₀ (hs k) (hs' k) (by decide))
  simp_rw [← cyc_weight A (hs k) (hs' k)] at hv
  change V = moment A (s k) - 2*∑ j, P k j * C k j + ∑ j, P k j^2 * prob (s k) j at hv
  have hcorr : (∑ j, P k j^2 * prob (s k) j) ≤ 4 * ∑ j, C k j^2 + 16*K^2 * W k := by
    simp only [W, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hp' := mul_le_mul_of_nonneg_left (le_abs_self (prob (s k) j-1/4)) (sq_nonneg (C k j))
    have hp'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc k j).1 (hc k j).2 2) (abs_nonneg (prob (s k) j-1/4))
    dsimp [P]; nlinarith
  have hp : (∑ j, P k j * C k j) = 4 * ∑ j, C k j^2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by dsimp [P]; ring
  rw [hp] at hv
  change a^2 + 4 * ∑ j, C k j^2 ≤ _
  linarith

end ET749
