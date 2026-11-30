module

public import Counting

@[expose] public section

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section

def natSummands (P T : Finset ℕ) (n : ℕ) := P.filter (fun a ↦ a ≤ n ∧ n-a ∈ T)
def natReps (P T : Finset ℕ) (n : ℕ) := (natSummands P T n).card

@[simp] theorem mem_natSummands {P T : Finset ℕ} {n a : ℕ} :
    a ∈ natSummands P T n ↔ a ∈ P ∧ a ≤ n ∧ n-a ∈ T := mem_filter

/-- All positive height slots for the given residues. -/
def liftStage {M : ℕ} (L : ℕ) (C : Finset (ZMod M)) :=
  (Icc 1 (L+1) ×ˢ C).image (fun x ↦ x.1*M+x.2.val)

theorem lift_card {M : ℕ} (L : ℕ) (C : Finset (ZMod M)) :
    (liftStage L C).card ≤ (L+1)*C.card := card_image_le.trans (by simp)

theorem mem_lift {M L n : ℕ} [NeZero M] {C : Finset (ZMod M)} :
    n ∈ liftStage L C ↔ M ≤ n ∧ n < (L+2)*M ∧ (n : ZMod M) ∈ C := by
  classical
  have hM := NeZero.pos M
  constructor
  · rintro hn
    obtain ⟨⟨q,c⟩,hh,rfl⟩ := mem_image.mp hn
    obtain ⟨hq,hc⟩ := mem_product.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    have hlow : 1*M ≤ q*M := Nat.mul_le_mul_right _ hl
    have hupp : q*M ≤ (L+1)*M := Nat.mul_le_mul_right _ hu
    have hv := c.val_lt
    refine ⟨by simpa using hlow.trans (Nat.le_add_right _ _),?_,?_⟩
    · change q*M+c.val < (L+2)*M
      rw [show L+2=L+1+1 by rfl, Nat.succ_mul]
      omega
    · simpa using hc
  · rintro ⟨hl,hu,hc⟩
    refine mem_image.mpr ⟨(n/M,(n:ZMod M)),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hc⟩,?_⟩
    · exact (Nat.le_div_iff_mul_le hM).mpr (by simpa using hl)
    · have hh := (Nat.div_lt_iff_lt_mul hM).mpr hu
      omega
    · change n/M*M+(n:ZMod M).val = n
      rw [ZMod.val_natCast, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem lift_covers {M L : ℕ} [NeZero M] (C : Finset (ZMod M)) (hc : C+C = univ)
    (n : ℕ) (hl : 3*M ≤ n) (hu : n < (2*L+3)*M) :
    n ∈ liftStage L C + liftStage L C := by
  have hM := NeZero.pos M
  obtain ⟨a,ha,b,hb,hab⟩ := mem_add.mp (show (n:ZMod M) ∈ C+C from hc ▸ mem_univ _)
  let s := a.val+b.val
  have hs : s % M = n % M := by simpa [s,ZMod.val_add,ZMod.val_natCast] using congrArg ZMod.val hab
  have qs : s/M < 2 := (Nat.div_lt_iff_lt_mul hM).mpr (by dsimp [s]; have := a.val_lt; have := b.val_lt; omega)
  have qlo := (Nat.le_div_iff_mul_le hM).mpr hl
  have qhi := (Nat.div_lt_iff_lt_mul hM).mpr hu
  let k := n/M-s/M
  let x := min (L+1) (k-1)
  let y := k-x
  have hk : 2 ≤ k ∧ k ≤ 2*L+2 := by
    constructor
    · change 2 ≤ n/M-s/M
      omega
    · exact (Nat.sub_le (n/M) (s/M)).trans (by omega)
  have hx : x ∈ Icc 1 (L+1) := by simp only [mem_Icc]; dsimp only [x]; omega
  have hy : y ∈ Icc 1 (L+1) := by simp only [mem_Icc]; dsimp only [y,x]; omega
  have he : x+y+s/M = n/M := by have hxk : x ≤ k := (min_le_right _ _).trans (Nat.sub_le _ _); dsimp only [y]; rw [Nat.add_sub_of_le hxk]; dsimp only [k]; omega
  have hn : (x*M+a.val) + (y*M+b.val) = n := by
    have hh := congrArg (fun j ↦ j*M) he
    have h1 := Nat.mod_add_div s M
    have h2 := Nat.mod_add_div n M
    rw [← hs] at h2
    rw [Nat.add_mul,Nat.add_mul] at hh
    dsimp [s] at *
    nlinarith only [hh,h1,h2]
  exact mem_add.mpr ⟨_,mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,ha⟩,rfl⟩,
    _,mem_image.mpr ⟨(y,b),mem_product.mpr ⟨hy,hb⟩,rfl⟩,hn⟩

/-- At most K values of the integer quotient lie over one residue for the old summand. -/
theorem lift_reps_le {M K : ℕ} [NeZero M] (P T : Finset ℕ) (A B : Finset (ZMod M))
    (hP : ∀ a ∈ P, a < K*M ∧ (a : ZMod M) ∈ A) (hT : ∀ b ∈ T, (b : ZMod M) ∈ B) (n : ℕ) :
    natReps P T n ≤ reps A B (n : ZMod M) * K := by
  classical
  apply card_le_of_fibers (natSummands P T n) (summands A B (n:ZMod M))
    (fun a : ℕ ↦ (a:ZMod M)) K
  · intro a ha
    obtain ⟨ha,hle,hb⟩ := mem_natSummands.mp ha
    exact mem_summands.mpr ⟨(hP a ha).2,by simpa [Nat.cast_sub hle] using hT _ hb⟩
  · intro z _
    rw [← card_range K]
    apply card_le_card_of_injOn (fun a : ℕ ↦ a/M)
    · intro a ha
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
        (hP a (mem_natSummands.mp (mem_filter.mp ha).1).1).1)
    · intro a ha b hb hab
      have he := congrArg ZMod.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      simp only [ZMod.val_natCast] at he
      have h1 := Nat.mod_add_div a M
      have h2 := Nat.mod_add_div b M
      change a/M = b/M at hab
      rw [he,hab] at h1
      omega

/-- The actual integer representation profile on the common height interval (Barrier 1). -/
theorem common_profile {M L : ℕ} [NeZero M] (P : Finset ℕ) (C : Finset (ZMod M)) (n : ℕ)
    (h : ∀ a ∈ P, a+M ≤ n ∧ n < a+(L+2)*M) :
    natReps P (liftStage L C) n = (P.filter (fun a : ℕ ↦ (n:ZMod M)-(a:ZMod M) ∈ C)).card := by
  unfold natReps
  apply congrArg Finset.card
  ext a
  simp only [mem_natSummands,mem_filter,mem_lift]
  by_cases ha : a ∈ P
  · obtain ⟨hl,hu⟩ := h a ha
    have hle : a ≤ n := by omega
    simp [ha,hle, show M ≤ n-a by omega, show n-a < (L+2)*M by omega,Nat.cast_sub hle]
  · simp [ha]

#print axioms lift_covers
#print axioms lift_reps_le
#print axioms common_profile
end
end LogBound
