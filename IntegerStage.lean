module

public import ModularCount
public import IntegerLift

@[expose] public section

namespace LogBound
open Finset Real Filter
open scoped Pointwise
noncomputable section
set_option maxRecDepth 6000

def height : ℕ := 16*8^32
def carrySize : ℕ := 2^32
def stageSize : ℕ := (height+1)*carrySize*18^8
def sameBound : ℕ := (height+2)*carrySize^3*18^16
def mixedFactor : ℕ := (height+2)*carrySize^2
def growth (n : ℕ) : ℝ := log n / log (log n)

structure StageSpec (p : ℕ) (P T : Finset ℕ) (C : ℝ) : Prop where
  size : T.card ≤ stageSize*p^16
  loc : ∀ a ∈ T, p^32 ≤ a ∧ a < (height+2)*p^32
  cover : ∀ n, 3*p^32 ≤ n → n < (2*height+3)*p^32 → n ∈ T+T
  same : ∀ n, natReps T T n ≤ sameBound
  mixed : ∀ n, (natReps P T n : ℝ) ≤ mixedFactor*C*growth p

/-- Pass the whole old set P through one finite-stage construction. -/
theorem integer_stages : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    ∀ [_hp : Fact p.Prime] (P : Finset ℕ), P.card ≤ stageSize*p^16 →
      (∀ a ∈ P, a < (height+2)*p^32) → ∃ T, StageSpec p P T C := by
  obtain ⟨C,hC,fin⟩ := finite_stage (stageSize:ℝ)
  refine ⟨C,hC,?_⟩
  filter_upwards [fin] with p hp
  intro _ P hsize hloc
  classical
  let R := P.image (fun a : ℕ ↦ (a:ZMod (p^32)))
  let E := encode p
  let D := R.map E.symm.toEmbedding
  have hd : D.card ≤ stageSize*p^16 := by
    dsimp only [D,R]
    rw [card_map]
    exact card_image_le.trans hsize
  obtain ⟨U,cover,hU⟩ := hp D (by exact_mod_cast hd)
  let T := liftStage height (labels U)
  let H := overflows p
  have hH : H.card ≤ carrySize := card_overflows p
  have sizeU := finite_size U (fun v ↦ (hU v).2.1)
  have sizeC : (labels U).card ≤ U.card*H.card := by
    unfold labels
    exact card_sub_le.trans (by simp [H])
  have hraw : D.map E.toEmbedding = R := by ext z; simp [D]
  have hm : ∀ v, (reps D U v : ℝ) ≤ C*growth p := fun v ↦ by
    simpa [growth,mul_div_assoc] using (hU v).2.2
  have nn : 0 ≤ C*growth p := (Nat.cast_nonneg _).trans (hm 0)
  have hT (a : ℕ) (ha : a ∈ T) := (mem_lift.mp ha)
  refine ⟨T,?_,fun a ha ↦ ⟨(hT a ha).1,(hT a ha).2.1⟩,
    lift_covers _ (labels_cover U cover),?_,?_⟩
  · calc
      T.card ≤ (height+1)*(labels U).card := lift_card _ _
      _ ≤ (height+1)*((18^8*p^16)*carrySize) :=
        Nat.mul_le_mul_left _ (sizeC.trans (Nat.mul_le_mul sizeU hH))
      _ = _ := by unfold stageSize; ring
  · intro n
    have hh := corrected_reps E H encode_add U U H H
      (K := (18^16:ℕ)) (fun v ↦ by exact_mod_cast (hU v).2.1) (n : ZMod (p^32))
    change (reps (labels U) (labels U) _ : ℝ) ≤ _ at hh
    have hn : reps (labels U) (labels U) (n : ZMod (p^32)) ≤ H.card*H.card*H.card*18^16 := by
      exact_mod_cast hh
    calc
      _ ≤ _ := lift_reps_le T T (labels U) (labels U)
        (fun a ha ↦ (hT a ha).2) (fun a ha ↦ (hT a ha).2.2) n
      _ ≤ (carrySize*carrySize*carrySize*18^16)*(height+2) := by gcongr; exact hn.trans (by gcongr)
      _ = _ := by unfold sameBound; ring
  · intro n
    have hh := corrected_reps E H encode_add D U {0} H hm (n : ZMod (p^32))
    rw [hraw] at hh
    simp only [sub_singleton,sub_zero,Finset.image_id',card_singleton,one_mul] at hh
    have hb := lift_reps_le P T R (labels U)
      (fun a ha ↦ ⟨hloc a ha,mem_image.mpr ⟨a,ha,rfl⟩⟩) (fun a ha ↦ (hT a ha).2.2) n
    calc
      _ ≤ (reps R (labels U) (n:ZMod (p^32)) : ℝ)*(height+2:ℕ) := by exact_mod_cast hb
      _ ≤ (((H.card*H.card:ℕ):ℝ)*(C*growth p))*(height+2:ℕ) := by
        exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
      _ ≤ (((carrySize*carrySize:ℕ):ℝ)*(C*growth p))*(height+2:ℕ) := by gcongr
      _ = _ := by unfold mixedFactor; push_cast; ring

#print axioms integer_stages
end
end LogBound
