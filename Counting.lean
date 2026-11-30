module

public import LogBoundCore

@[expose] public section

namespace LogBound

open Finset
open scoped BigOperators
noncomputable section

/-- The first summand determines the second in an ordered representation. -/
def summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : Finset A := s.filter (fun a ↦ v - a ∈ t)

def reps {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : ℕ := (summands s t v).card

@[simp] theorem mem_summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    {s t : Finset A} {v a : A} : a ∈ summands s t v ↔ a ∈ s ∧ v - a ∈ t :=
  Finset.mem_filter

/-- Count points by their image. Each image value in b accounts for at most k points. -/
theorem card_le_of_fibers {A B : Type*} [DecidableEq B]
    (s : Finset A) (b : Finset B) (f : A → B) (k : ℕ)
    (maps : ∀ a ∈ s, f a ∈ b)
    (bound : ∀ z ∈ b, (s.filter fun a ↦ f a = z).card ≤ k) : s.card ≤ b.card * k := by
  classical
  calc
    s.card = ∑ z ∈ b, (s.filter fun a ↦ f a = z).card := by
      exact Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _z ∈ b, k := Finset.sum_le_sum bound
    _ = _ := by simp

/-- If the total of all exception counts is strictly below the number of choices,
one choice meets every requirement. -/
theorem exists_outside_bad {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (tests : Finset I) (bad : I → Finset Ω)
    (budget : ∑ i ∈ tests, (bad i).card < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i ∈ tests, ω ∉ bad i := by
  classical
  have h : (tests.biUnion bad).card < (Finset.univ : Finset Ω).card :=
    Finset.card_biUnion_le.trans_lt (by simpa using budget)
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨ω, fun i hi h ↦ hω (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩

#print axioms card_le_of_fibers
#print axioms exists_outside_bad
end
end LogBound
