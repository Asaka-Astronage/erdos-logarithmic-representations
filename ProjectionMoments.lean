module

public import ProjectionCount
public import Moments

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {A W : Type*} [DecidableEq W]

def fiber (D : Finset A) (f : A → W) (z : W) := D.filter (fun a ↦ f a = z)

def energy [Fintype W] (D : Finset A) (f : A → W) : ℝ :=
  ∑ z, (((fiber D f z).card : ℝ) - D.card / (Fintype.card W : ℝ))^2

/-- The diagonal pairs are included in this collision sum. -/
theorem energy_eq [Fintype W] [Nonempty W] (D : Finset A) (f : A → W) :
    energy D f = (∑ a ∈ D, ∑ b ∈ D, if f b = f a then (1:ℝ) else 0)
      - (D.card : ℝ)^2 / Fintype.card W := by
  classical
  let m (z : W) : ℝ := (fiber D f z).card
  have hmass : ∑ z, m z = D.card := by
    dsimp only [m,fiber]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := f)
      (t := (univ : Finset W)) (s := D) (fun a _ ↦ mem_univ (f a))).symm
  have hcollision : ∑ z, m z * m z = ∑ a ∈ D, m (f a) := by
    calc
      _ = ∑ z, ∑ a ∈ D, if f a = z then m z else 0 := by
        apply sum_congr rfl
        intro z _
        rw [← sum_filter]
        simp [m, fiber]
      _ = _ := by rw [sum_comm]; simp
  have h := LogBoundCore.fiber_energy m rfl (by positivity) hmass
  change (∑ z, (m z - _ )^2) = _ 
  rw [h]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, hcollision, hmass]
  simp [m, fiber]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype W] [Fintype (V →ₗ[K] V)]

theorem mean_energy (P : V →ₗ[K] W) (hP : Function.Surjective P) (D : Finset V) :
    mean (fun G : V →ₗ[K] V ↦ energy D (fun a ↦ P (G a))) ≤ D.card := by
  classical
  let Q : ℝ := Fintype.card W
  have pairBound (a b : V) :
      mean (fun G : V →ₗ[K] V ↦ if P (G b) = P (G a) then (1:ℝ) else 0) ≤
      (if b = a then 1 else 0) + 1 / Q := by
    by_cases h : b = a
    · simp [h, Q]
    · simp only [h, ite_false, zero_add]
      have eqp (G : V →ₗ[K] V) : P (G b) = P (G a) ↔ P (G (b-a)) = 0 := by simp [sub_eq_zero]
      simp_rw [eqp]
      exact (mean_indicator _).trans_le (projection_one P hP (sub_ne_zero.mpr h)).le
  simp_rw [energy_eq]
  rw [mean_sub, mean_const, mean_sum]
  simp_rw [mean_sum]
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ a ∈ D, ∑ b ∈ D, ((if b = a then 1 else 0) + 1 / Q) :=
      sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ pairBound a b
    _ = _ := by simp [sum_add_distrib, Q, pow_two]; ring

/-- Distinct first two points and a third point outside their affine line. -/
def independentTriple (a b c : V) : Prop :=
  b ≠ a ∧ c-a ∉ Submodule.span K {b-a}

def triples (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Finset V) : Finset (V × V × V) := by
  classical
  exact (D ×ˢ D ×ˢ D).filter fun u ↦ independentTriple (K := K) u.1 u.2.1 u.2.2

def tripleCount (K : Type*) {V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Finset V) (f : V → W) : ℝ := by
  classical
  exact Nat.cast ((triples K D).filter (fun u ↦ f u.2.1 = f u.1 ∧ f u.2.2 = f u.1)).card

theorem mean_triples (P : V →ₗ[K] W) (hP : Function.Surjective P) (D : Finset V) :
    mean (fun G : V →ₗ[K] V ↦ tripleCount (K := K) D (fun a ↦ P (G a))) ≤
      (D.card : ℝ)^3 / (Fintype.card W : ℝ)^2 := by
  classical
  let q : ℝ := Fintype.card W
  unfold tripleCount
  simp_rw [Finset.natCast_card_filter, mean_sum]
  have per (u : V × V × V) (hu : u ∈ triples K D) :
      mean (fun G : V →ₗ[K] V ↦ if P (G u.2.1) = P (G u.1) ∧ P (G u.2.2) = P (G u.1)
        then (1 : ℝ) else 0) = 1 / q^2 := by
    obtain ⟨hab,hc⟩ := (mem_filter.mp hu).2
    have eqp (G : V →ₗ[K] V) (x : V) : P (G x) = P (G u.1) ↔ P (G (x-u.1)) = 0 := by simp [sub_eq_zero]
    simp_rw [eqp]
    rw [mean_indicator]
    exact projection_two P hP (sub_ne_zero.mpr hab) hc
  rw [sum_congr rfl per, sum_const, nsmul_eq_mul]
  have size : (triples K D).card ≤ D.card^3 :=
    (card_filter_le ..).trans (by simp [pow_succ, mul_assoc])
  calc
    _ = ((triples K D).card : ℝ) / q^2 := by ring
    _ ≤ _ := by gcongr; exact_mod_cast size

#print axioms mean_energy
#print axioms mean_triples
end
end LogBound
