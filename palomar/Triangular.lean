module

public import Parabolas

@[expose] public section

namespace LogBound

open Finset
noncomputable section

abbrev Word (K : Type*) (d : ℕ) := Fin d → K × K
abbrev Menu (K : Type*) (d : ℕ) := (i : Fin d) → Word K i.val → K

def takeWord {K : Type*} {d : ℕ} (z : Word K d) {k : ℕ} (hk : k ≤ d) : Word K k :=
  fun j ↦ z (j.castLE hk)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def paths {d : ℕ} (s : Finset K) (F : Menu K d) : Finset (Word K d) :=
  univ.filter fun z ↦ ∀ i, z i ∈ planeRow s (F i (takeWord z i.isLt.le))

def trimMenu {d : ℕ} (F : Menu K (d+1)) : Menu K d := fun i ↦ F i.castSucc

theorem mem_paths_succ {d : ℕ} {s : Finset K} {F : Menu K (d+1)} {z : Word K (d+1)} :
    z ∈ paths s F ↔ Fin.init z ∈ paths s (trimMenu F) ∧
      z (Fin.last d) ∈ planeRow s (F (Fin.last d) (Fin.init z)) := by
  simp only [paths, mem_filter, mem_univ, true_and, Fin.forall_fin_succ']
  rfl

omit [Fintype K] [DecidableEq K] in
private theorem init_sub {d : ℕ} (v z : Word K (d+1)) :
    Fin.init (v-z) = Fin.init v - Fin.init z := rfl

/-- One extension of a pair of prefixes costs at most eighteen ordered choices.
The left and right tables can be different. -/
theorem triangular_reps {s : Finset K} (hs : RowBasis s) (d : ℕ)
    (F H : Menu K d) (v : Word K d) :
    1 ≤ reps (paths s F) (paths s H) v ∧ reps (paths s F) (paths s H) v ≤ 18^d := by
  classical
  induction d with
  | zero =>
    simp [reps, summands, paths, Subsingleton.elim (![] : Word K 0) default]
  | succ d ih =>
    let old := summands (paths s (trimMenu F)) (paths s (trimMenu H)) (Fin.init v)
    let now := summands (paths s F) (paths s H) v
    let lastRow (q : Word K d) := summands
      (planeRow s (F (Fin.last d) q)) (planeRow s (H (Fin.last d) (Fin.init v-q)))
      (v (Fin.last d))
    have step (z : Word K (d+1)) :
        z ∈ now ↔ Fin.init z ∈ old ∧ z (Fin.last d) ∈ lastRow (Fin.init z) := by
      dsimp only [now, old, lastRow]
      simp only [mem_summands, mem_paths_succ, init_sub, Pi.sub_apply]
      tauto
    have hr (q : Word K d) : 1 ≤ (lastRow q).card ∧ (lastRow q).card ≤ 18 := row_reps s hs _ _ _
    obtain ⟨hl,hu⟩ := ih (trimMenu F) (trimMenu H) (Fin.init v)
    change 1 ≤ old.card at hl
    change old.card ≤ _ at hu
    change 1 ≤ now.card ∧ now.card ≤ _
    constructor
    · obtain ⟨q,hq⟩ := card_pos.mp hl
      obtain ⟨z,hz⟩ := card_pos.mp (hr q).1
      apply card_pos.mpr
      refine ⟨Fin.snoc q z, (step _).mpr ?_⟩
      simpa using And.intro hq hz
    · calc
        _ ≤ old.card * 18 := by
          apply card_le_of_fibers now old Fin.init 18 (fun z hz ↦ ((step z).mp hz).1)
          intro q _
          let source := now.filter (fun z ↦ Fin.init z = q)
          calc
            source.card ≤ (lastRow q).card := by
              apply Finset.card_le_card_of_injOn (fun z ↦ z (Fin.last d))
              · intro z hz
                obtain ⟨h1,h2⟩ := mem_filter.mp hz
                simpa [← h2] using ((step z).mp h1).2
              · intro x hx y hy hxy
                have hinit : Fin.init x = Fin.init y :=
                  (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
                funext i
                refine Fin.lastCases hxy (fun j ↦ ?_) i
                exact congrFun hinit j
            _ ≤ 18 := (hr q).2
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hu

/-- The self-sum properties hold for every triangular table and every depth. -/
theorem all_tables_basis (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ s : Finset (ZMod p), RowBasis s ∧ ∀ d (F : Menu (ZMod p) d) (v : Word (ZMod p) d),
      1 ≤ reps (paths s F) (paths s F) v ∧ reps (paths s F) (paths s F) v ≤ 18^d := by
  obtain ⟨s,hs⟩ := three_parabolas p hp
  exact ⟨s,hs,fun d F v ↦ triangular_reps hs d F F v⟩

#print axioms triangular_reps
#print axioms all_tables_basis
end
end LogBound
