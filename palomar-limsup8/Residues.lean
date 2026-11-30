module

public import Abel

@[expose] public section

open Finset Filter
open scoped Topology
noncomputable section
namespace ET749
abbrev Q := ZMod 4

variable {q : ℕ} [NeZero q]

def part (v : ℕ → ℝ) (j : ZMod q) (n : ℕ) : ℝ := if (n : ZMod q) = j then v n else 0

omit [NeZero q] in
lemma Bdd.part {v : ℕ → ℝ} (hv : Bdd v) (j : ZMod q) : Bdd (part v j) := by
  obtain ⟨K,hK⟩ := hv
  refine ⟨K, fun n ↦ ?_⟩
  unfold ET749.part
  split
  · exact hK n
  · simpa using (abs_nonneg _).trans (hK n)

lemma Bdd.const (c : ℝ) : Bdd (fun _ ↦ c) := ⟨|c|,fun _ ↦ le_rfl⟩

lemma Bdd.mul {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) : Bdd (fun n ↦ u n * v n) := by
  obtain ⟨K,hK⟩ := hu
  obtain ⟨L,hL⟩ := hv
  exact ⟨K*L,fun n ↦ by rw [abs_mul]; exact mul_le_mul (hK n) (hL n) (abs_nonneg _) ((abs_nonneg _).trans (hK n))⟩

lemma bdd_period (P : ZMod q → ℝ) : Bdd (fun n ↦ P n) := ⟨∑ j, |P j|, fun n ↦
  single_le_sum (f := fun j ↦ |P j|) (fun _ _ ↦ abs_nonneg _) (mem_univ (n : ZMod q))⟩

def cyc (u : ZMod q → ℝ) (j : ZMod q) := ∑ i, u i * u (j-i)

private def conv (u v : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ antidiagonal n, u p.1 * v p.2

private lemma mass_mul {u v : ℕ → ℝ} (hu : Bdd u) (hv : Bdd v) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    mass u t * mass v t = mass (conv u v) t := by
  unfold mass
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (sum_mass hu ht ht').norm (sum_mass hv ht ht').norm]
  apply tsum_congr
  intro n
  rw [conv, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

private lemma parts_conv (A : Set ℕ) (j : ZMod q) (n : ℕ) :
    (∑ i : ZMod q, conv (part (ind A) i) (part (ind A) (j-i)) n) =
      part (fun n ↦ (r A n : ℝ)) j n := by
  simp only [conv]
  rw [sum_comm]
  by_cases h : (n : ZMod q) = j
  · simp only [part, h, ↓reduceIte, r_coeff]
    apply sum_congr rfl
    intro p hp
    have he := HasAntidiagonal.mem_antidiagonal.mp hp
    have hadd : (p.1 : ZMod q) + p.2 = j := by rw [← Nat.cast_add, he,h]
    have hsub : (p.2 : ZMod q) = j - p.1 := by rw [← hadd]; abel
    simp [ite_mul, hsub]
  · simp only [part, h, ↓reduceIte]
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro i _
    have he := HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : (p.1 : ZMod q) = i <;> by_cases h2 : (p.2 : ZMod q) = j-i <;> simp [h1,h2]
    exfalso; apply h
    rw [← he, Nat.cast_add,h1,h2]; abel

lemma mass_parts_sq (A : Set ℕ) (j : ZMod q) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    cyc (fun i ↦ mass (part (ind A) i) t) j =
      mass (part (fun n ↦ (r A n : ℝ)) j) t := by
  unfold cyc
  have h (i : ZMod q) := mass_mul ((bdd_ind A).part i) ((bdd_ind A).part (j-i)) ht ht'
  simp_rw [h, mass]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro n
    rw [← sum_mul, parts_conv]
  · intro i _
    have H := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (sum_mass ((bdd_ind A).part i) ht ht').norm (sum_mass ((bdd_ind A).part (j-i)) ht ht').norm
    apply H.of_norm.congr
    intro n
    rw [conv, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

lemma period_mass (v : ℕ → ℝ) (hv : Bdd v) (P : ZMod q → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    mass (fun n ↦ P n * v n) t = ∑ j, P j * mass (part v j) t := by
  unfold mass
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_congr; intro n
    simp [part, mul_ite, ite_mul, mul_assoc]
  · intro j _
    exact (sum_mass (hv.part j) ht ht').mul_left _

lemma total_mass (v : ℕ → ℝ) (hv : Bdd v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    mass v t = ∑ j : ZMod q, mass (part v j) t := by
  simpa using period_mass v hv (fun _ : ZMod q ↦ 1) ht ht'

lemma class_probability (j : ZMod q) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    avg (part (fun _ ↦ 1) j) t = t^j.val / (∑ i ∈ range q, t^i) := by
  rw [avg,mass,Nat.sumByResidueClasses (sum_mass ((Bdd.const 1).part j) ht ht') q]
  have hf (i : ZMod q) : (∑' m : ℕ, part (fun _ ↦ 1) j (i.val + q*m) * t^(i.val+q*m)) =
      if i = j then t^i.val * ∑' m : ℕ, (t^q)^m else 0 := by
    by_cases h : i = j <;> simp [part,h,pow_add,pow_mul,tsum_mul_left]
  simp_rw [hf]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [tsum_geometric_of_lt_one (pow_nonneg ht q) (pow_lt_one₀ ht ht' (NeZero.ne q))]
  have h1 : 0 < 1-t^q := sub_pos.mpr (pow_lt_one₀ ht ht' (NeZero.ne q))
  have hgeom := geom_sum_mul_neg t q
  have h2 : 0 < ∑ i ∈ range q, t^i := pos_of_mul_pos_left (hgeom.symm ▸ h1) (by linarith)
  field_simp
  linear_combination (t^j.val) * hgeom

lemma centered_avg (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K)
    (P : ZMod q → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    avg (fun n ↦ ((r A n : ℝ)-P n)^2) t =
      avg (fun n ↦ (r A n : ℝ)^2) t -
        2 * ∑ j, P j * avg (part (fun n ↦ (r A n : ℝ)) j) t +
        ∑ j, P j^2 * avg (part (fun _ ↦ 1) j) t := by
  let R (n : ℕ) : ℝ := r A n
  have hr : Bdd R := ⟨K,fun n ↦ by simpa [R] using hK n⟩
  have hp := bdd_period P
  have h₁ := sum_mass hr.sq ht ht'
  have h₂ := (sum_mass (hp.mul hr) ht ht').mul_left 2
  have h₃ := sum_mass (bdd_period (fun j : ZMod q ↦ P j^2)) ht ht'
  have he n : (R n - P n)^2 * t^n = R n ^ 2 * t^n - 2 * (P n * R n * t^n) + P n^2*t^n := by ring
  change (1-t)*(∑' n, (R n - P n)^2*t^n) = _
  simp_rw [he]
  rw [(h₁.sub h₂).tsum_add h₃, h₁.tsum_sub h₂, tsum_mul_left]
  have hper := period_mass R hr P ht ht'
  have hone := period_mass (fun _ ↦ 1) (Bdd.const _) (fun j ↦ P j^2) ht ht'
  simp only [mul_one] at hone
  change (1-t)*(mass (fun n ↦ R n^2) t - 2 * mass (fun n ↦ P n * R n) t
    + mass (fun n : ℕ ↦ P n^2) t) = _
  rw [hper,hone]
  simp only [avg, mul_sub, mul_add, mul_sum, R]
  ring_nf

end ET749
