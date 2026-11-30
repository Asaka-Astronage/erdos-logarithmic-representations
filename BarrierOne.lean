module

public import Digits
public import IntegerLift

@[expose] public section

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section
set_option maxRecDepth 6000

def profile {M : ℕ} (P : Finset ℕ) (C : Finset (ZMod M)) (t : ZMod M) :=
  (P.filter fun a : ℕ ↦ t-(a:ZMod M) ∈ C).card

theorem profile_upper {M : ℕ} [NeZero M] (L : ℕ) (P : Finset ℕ) (C : Finset (ZMod M)) (n : ℕ) :
    natReps P (liftStage L C) n ≤ profile P C n := by
  apply card_le_card
  intro a ha
  obtain ⟨ha,hle,hb⟩ := mem_natSummands.mp ha
  exact mem_filter.mpr ⟨ha,by simpa [Nat.cast_sub hle] using (mem_lift.mp hb).2.2⟩

/-- Throughout one interval of M consecutive integers all cyclic profiles are realized. -/
theorem all_profiles {M L : ℕ} [NeZero M] (P : Finset ℕ) (C : Finset (ZMod M)) (hP : P.Nonempty)
    (width : P.max' hP - P.min' hP ≤ L*M) :
    ∃ b : ℕ, (∀ n ∈ Ico b (b+M), natReps P (liftStage L C) n = profile P C n) ∧
      ∀ t : ZMod M, ∃ n ∈ Ico b (b+M), (n:ZMod M) = t := by
  let b := P.max' hP + M
  refine ⟨b,?_,?_⟩
  · intro n hn
    apply common_profile
    intro a ha
    have m := P.min'_le a ha
    have u := P.le_max' a ha
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    dsimp [b] at lo hi
    rw [Nat.add_mul]
    omega
  · intro t
    let a := t-(b:ZMod M)
    refine ⟨b+a.val, mem_Ico.mpr ⟨by omega,Nat.add_lt_add_left a.val_lt b⟩,?_⟩
    simp [a]

/-- The same integer and residue simultaneously maximize their two respective profiles.
This expresses the equality of the two maxima in Barrier 1 without an infinite maximum. -/
theorem common_peak {M L : ℕ} [NeZero M] (P : Finset ℕ) (C : Finset (ZMod M)) (hP : P.Nonempty)
    (width : P.max' hP - P.min' hP ≤ L*M) :
    ∃ (n : ℕ) (t : ZMod M), natReps P (liftStage L C) n = profile P C t ∧
      (∀ m, natReps P (liftStage L C) m ≤ natReps P (liftStage L C) n) ∧
      ∀ u, profile P C u ≤ profile P C t := by
  obtain ⟨b,hb,hr⟩ := all_profiles P C hP width
  obtain ⟨t,_,ht⟩ := exists_max_image univ (profile P C) univ_nonempty
  obtain ⟨n,hn,he⟩ := hr t
  have eqn : natReps P (liftStage L C) n = profile P C t := (hb n hn).trans (he ▸ rfl)
  exact ⟨n,t,eqn,fun m ↦ eqn ▸ (profile_upper L P C m).trans (ht _ (mem_univ _)),fun u ↦ ht u (mem_univ _)⟩

def residueWeight {p : ℕ} [NeZero p] (P : Finset ℕ) (e : Space p) :=
  (P.filter fun a : ℕ ↦ (a:ZMod (p^32)) = encode p e).card

/-- The profile at E(v) dominates the group convolution with the old-residue multiplicities. -/
theorem weighted_profile {p : ℕ} [NeZero p] (P : Finset ℕ) (U : Finset (Space p)) (v : Space p) :
    (∑ e : Space p, if v-e ∈ U then residueWeight P e else 0) ≤ profile P (labels U) (encode p v) := by
  classical
  let e (a : ℕ) := (encode p).symm (a:ZMod (p^32))
  let S := P.filter fun a ↦ v-e a ∈ U
  have sum : S.card = ∑ x, if v-x ∈ U then residueWeight P x else 0 := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := univ) (f := e) (fun _ _ ↦ mem_univ _)]
    apply sum_congr rfl
    intro x _
    by_cases hx : v-x ∈ U
    · simp only [hx, ite_true]
      apply congrArg Finset.card
      ext a
      have iff : e a = x ↔ (a:ZMod (p^32)) = encode p x := (encode p).symm_apply_eq
      simp only [S, mem_filter]
      grind
    · simp only [hx, ite_false, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hx ((mem_filter.mp ha).2 ▸ (mem_filter.mp (mem_filter.mp ha).1).2)
  rw [← sum]
  apply card_le_card
  intro a ha
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨h,hh,eqh⟩ := encode_add (e a) (v-e a)
  have h1 : e a + (v-e a) = v := by abel
  have he : encode p (e a) = (a:ZMod (p^32)) := Equiv.apply_symm_apply ..
  rw [h1,he] at eqh
  apply mem_filter.mpr
  exact ⟨ha,mem_sub.mpr ⟨_,mem_map.mpr ⟨v-e a,hu,rfl⟩,h,hh,by
    change encode p (v-e a)-h = encode p v-(a:ZMod (p^32))
    linear_combination (norm := abel) eqh⟩⟩

#print axioms common_peak
#print axioms weighted_profile
end
end LogBound
