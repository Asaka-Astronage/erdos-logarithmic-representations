module

public import IntegerStage

@[expose] public section

namespace LogBound
open Finset Filter
noncomputable section

def past (T : ℕ → Finset ℕ) (k : ℕ) := (range k).biUnion T

/-- The initial scale absorbs the prime threshold from the finite theorem. -/
private theorem scales (N : ℕ) : ∃ p : ℕ → ℕ, (∀ k, (p k).Prime ∧ N ≤ p k ∧ 64 ≤ p k) ∧
    ∀ k, 2*p k ≤ p (k+1) ∧ p (k+1) ≤ 8*p k := by
  let b := max N 64
  have hb : 0 < b := by dsimp [b]; omega
  have ex (k : ℕ) := Nat.exists_prime_lt_and_le_two_mul (b*4^k) (by positivity)
  choose p hprime hl hu using ex
  refine ⟨p,fun k ↦ ⟨hprime k,?_,?_⟩,fun k ↦ ?_⟩
  · exact (Nat.le_max_left _ _).trans ((Nat.le_mul_of_pos_right b (by positivity)).trans (hl k).le)
  · exact (Nat.le_max_right _ _).trans ((Nat.le_mul_of_pos_right b (by positivity)).trans (hl k).le)
  · have lo := hl (k+1)
    have up := hu (k+1)
    rw [pow_succ] at lo up
    constructor <;> nlinarith only [lo,up,hl k,hu k]

structure Sequence (p : ℕ → ℕ) (T : ℕ → Finset ℕ) (C : ℝ) : Prop where
  prime : ∀ k, (p k).Prime
  large : ∀ k, 64 ≤ p k
  ratio : ∀ k, 2*p k ≤ p (k+1) ∧ p (k+1) ≤ 8*p k
  stage : ∀ k, StageSpec (p k) (past T k) (T k) C

/-- Choose each new integer stage only after its entire finite past is known. -/
theorem exists_sequence : ∃ (C : ℝ) (p : ℕ → ℕ) (T : ℕ → Finset ℕ), 0 < C ∧ Sequence p T C := by
  classical
  obtain ⟨C,hC,event⟩ := integer_stages
  obtain ⟨N,hn⟩ := eventually_atTop.1 event
  obtain ⟨p,hp,ratio⟩ := scales N
  let Valid (k : ℕ) (P : Finset ℕ) := P.card ≤ stageSize*(p k)^16 ∧
    ∀ a ∈ P, a < (height+2)*(p k)^32
  let State (k : ℕ) := {P : Finset ℕ // Valid k P}
  have chooseNext (k : ℕ) (P : State k) : ∃ T, StageSpec (p k) P.val T C := by
    let : Fact (p k).Prime := ⟨(hp k).1⟩
    exact hn (p k) (hp k).2.1 P.val P.property.1 P.property.2
  choose next spec using chooseNext
  have step (k : ℕ) (P : State k) : Valid (k+1) (P.val ∪ next k P) := by
    have h := (ratio k).1
    have hmono : p k ≤ p (k+1) := by omega
    constructor
    · calc
        _ ≤ P.val.card+(next k P).card := card_union_le ..
        _ ≤ stageSize*(p k)^16 + stageSize*(p k)^16 := Nat.add_le_add P.property.1 (spec k P).size
        _ ≤ stageSize*(2*p k)^16 := by
          rw [mul_pow]
          nlinarith only [Nat.zero_le (stageSize*(p k)^16)]
        _ ≤ _ := by gcongr
    · intro a ha
      have hlt : a < (height+2)*(p k)^32 := (mem_union.mp ha).elim
        (P.property.2 a) (fun h ↦ ((spec k P).loc a h).2)
      exact hlt.trans_le (by gcongr)
  let state : (k : ℕ) → State k := Nat.rec
    (⟨∅,by simp [Valid]⟩ : State 0)
    (fun k P ↦ ⟨P.val ∪ next k P,step k P⟩)
  let T (k : ℕ) := next k (state k)
  have old (k : ℕ) : (state k).val = past T k := by
    induction k with
    | zero => simp [state,past]
    | succ k ih =>
      change (state k).val ∪ T k = _
      rw [ih]
      rw [past,past,Finset.range_add_one,Finset.biUnion_insert]
      exact union_comm _ _
  exact ⟨C,p,T,hC,fun k ↦ (hp k).1,fun k ↦ (hp k).2.2,ratio,
    fun k ↦ old k ▸ spec k (state k)⟩

#print axioms exists_sequence
end
end LogBound
