module

public import SequenceBounds

@[expose] public section

namespace LogBound
open Finset Filter Real
open scoped Pointwise
noncomputable section

/-- The possible first summands in an ordered representation of n. -/
def firstSummands (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun a ↦ a ∈ S ∧ n-a ∈ S)

/-- Ordered representation number, including a diagonal pair just once. -/
def r (S : Set ℕ) (n : ℕ) := (firstSummands S n).card

@[simp] theorem mem_firstSummands {S : Set ℕ} {a n : ℕ} :
    a ∈ firstSummands S n ↔ a ≤ n ∧ a ∈ S ∧ n-a ∈ S := by
  classical
  simp [firstSummands]

/-- Identification with the usual ordered pairs on the natural-number antidiagonal. -/
theorem r_eq_orderedPairs (S : Set ℕ) (n : ℕ) [DecidablePred (· ∈ S)] :
    r S n = ((antidiagonal n).filter (fun ab ↦ ab.1 ∈ S ∧ ab.2 ∈ S)).card := by
  classical
  let f (a : ℕ) := (a,n-a)
  have inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have he : (firstSummands S n).image f =
      (antidiagonal n).filter (fun ab ↦ ab.1 ∈ S ∧ ab.2 ∈ S) := by
    ext ⟨a,b⟩
    simp only [mem_image,mem_firstSummands,mem_filter,HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨x,⟨hle,hx,hb⟩,h⟩
      obtain rfl : x = a := congrArg Prod.fst h
      obtain rfl : n-x = b := congrArg Prod.snd h
      exact ⟨Nat.add_sub_of_le hle,hx,hb⟩
    · rintro ⟨hab,ha,hb⟩
      have heq : n-a = b := by omega
      exact ⟨a,⟨by omega,ha,heq ▸ hb⟩,Prod.ext rfl heq⟩
  rw [← he, card_image_of_injective _ inj]
  rfl

/-- Charge a pair to the larger of its two stage indices. -/
def stageSummands (T : ℕ → Finset ℕ) (k n : ℕ) : Finset ℕ :=
  let mixed := natSummands (past T k) (T k) n
  natSummands (T k) (T k) n ∪ mixed ∪ mixed.image (fun x ↦ n-x)

theorem stageSummands_card (T : ℕ → Finset ℕ) (k n : ℕ) :
    (stageSummands T k n).card ≤ natReps (T k) (T k) n + 2*natReps (past T k) (T k) n := by
  let self := natSummands (T k) (T k) n
  let mix := natSummands (past T k) (T k) n
  calc
    _ ≤ (self ∪ mix).card + (mix.image (fun x ↦ n-x)).card := card_union_le ..
    _ ≤ (self.card+mix.card) + mix.card := Nat.add_le_add (card_union_le ..) card_image_le
    _ = _ := by dsimp [self,mix,natReps]; omega

variable {p : ℕ → ℕ} {T : ℕ → Finset ℕ} {C : ℝ} (seq : Sequence p T C)
include seq

theorem charge (n : ℕ) : firstSummands (unionStages T) n ⊆ (active p n).biUnion (fun k ↦ stageSummands T k n) := by
  intro a ha
  obtain ⟨hle,⟨i,hi⟩,⟨j,hj⟩⟩ := mem_firstSummands.mp ha
  have add : a+(n-a) = n := Nat.add_sub_of_le hle
  have add' : n-a+a = n := Nat.sub_add_cancel hle
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hP : a ∈ past T j := mem_biUnion.mpr ⟨i,mem_range.mpr hij,hi⟩
    have hactive := active_of_stage seq hj (mem_union_left _ hP)
    rw [add'] at hactive
    exact mem_biUnion.mpr ⟨j,hactive,mem_union_left _ (mem_union_right _
      (mem_natSummands.mpr ⟨hP,hle,hj⟩))⟩
  · have hactive := active_of_stage seq hi (mem_union_right _ hj)
    rw [add] at hactive
    exact mem_biUnion.mpr ⟨i,hactive,mem_union_left _ (mem_union_left _
      (mem_natSummands.mpr ⟨hi,hle,hj⟩))⟩
  · have hP : n-a ∈ past T i := mem_biUnion.mpr ⟨j,mem_range.mpr hji,hj⟩
    have hactive := active_of_stage seq hi (mem_union_left _ hP)
    rw [add] at hactive
    have hm : n-a ∈ natSummands (past T i) (T i) n :=
      mem_natSummands.mpr ⟨hP,Nat.sub_le _ _,by simpa [Nat.sub_sub_self hle] using hi⟩
    exact mem_biUnion.mpr ⟨i,hactive,mem_union_right _ (mem_image.mpr
      ⟨n-a,hm,Nat.sub_sub_self hle⟩)⟩

def totalConstant (C : ℝ) : ℝ := (radius:ℝ)*(sameBound+2*mixedFactor*C)

theorem union_reps (hC : 0 < C) (n : ℕ) (hn : 64 ≤ n) :
    (r (unionStages T) n : ℝ) ≤ totalConstant C * growth n := by
  let K : ℝ := (sameBound:ℝ)+2*mixedFactor*C
  have gn := (growth_bounds hn (le_refl n)).1
  have bound (k : ℕ) (hk : k ∈ active p n) : ((stageSummands T k n).card : ℝ) ≤ K*growth n := by
    have hscale := (mem_filter.mp hk).2.1
    have hpn : p k ≤ n := le_trans (Nat.le_pow (by decide : 0 < 32)) hscale
    have hlog := (growth_bounds (seq.large k) hpn).2
    have hs : (natReps (T k) (T k) n : ℝ) ≤ sameBound := by exact_mod_cast (seq.stage k).same n
    have hmix := (seq.stage k).mixed n
    calc
      _ ≤ (natReps (T k) (T k) n : ℝ)+2*natReps (past T k) (T k) n := by exact_mod_cast stageSummands_card T k n
      _ ≤ (sameBound:ℝ) + 2*(mixedFactor*C*growth (p k)) := by gcongr
      _ ≤ (sameBound:ℝ)*growth n + 2*(mixedFactor*C*growth n) := by
        gcongr
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) gn
      _ = K*growth n := by dsimp [K]; ring
  have hc := (card_le_card (charge seq n)).trans card_biUnion_le
  have hK : 0 ≤ K*growth n := mul_nonneg (by dsimp [K]; positivity) (by linarith)
  calc
    _ ≤ ∑ k ∈ active p n, ((stageSummands T k n).card : ℝ) := by unfold r; exact_mod_cast hc
    _ ≤ ∑ _k ∈ active p n, K*growth n := sum_le_sum bound
    _ = ((active p n).card : ℝ)*(K*growth n) := by simp
    _ ≤ (radius:ℝ)*(K*growth n) := mul_le_mul_of_nonneg_right (by exact_mod_cast active_card seq n) hK
    _ = _ := by dsimp [totalConstant,K]; ring

omit seq

/-- The positive-integer form of Theorem L, with ordered representation counts. -/
theorem theorem_L_positive : ∃ S : Set ℕ, 0 ∉ S ∧
    (∀ᶠ n in atTop, n ∈ S + S) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  obtain ⟨C,p,T,hC,seq⟩ := exists_sequence
  refine ⟨unionStages T,?_,?_,totalConstant C,?_,?_⟩
  · rintro ⟨k,hk⟩
    exact (scale_pos seq k).not_ge ((seq.stage k).loc _ hk).1
  · filter_upwards [eventually_ge_atTop (3*scale p 0)] with n hn
    exact union_covers seq n hn
  · have hr : 0 < radius := by decide
    have hs : 0 < sameBound := by decide
    unfold totalConstant
    positivity
  · filter_upwards [eventually_ge_atTop 64] with n hn
    simpa only [growth, mul_div_assoc] using union_reps seq hC n hn

/-- Formal-conjectures statement of the pointwise upper bound in Theorem L. -/
theorem theorem_L : ∃ S : Set ℕ, (∀ᶠ n in atTop, n ∈ S + S) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  obtain ⟨S,_,hcover,C,_,hbound⟩ := theorem_L_positive
  exact ⟨S,hcover,C,hbound⟩

#print axioms r_eq_orderedPairs
#print axioms union_reps
#print axioms theorem_L_positive
#print axioms theorem_L
end
end LogBound
