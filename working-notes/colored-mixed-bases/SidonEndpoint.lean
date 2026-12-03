import Mathlib

namespace SidonEndpoint

open Finset

abbrev F := Finset ℕ

def sidon (S : F) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

instance (S : F) : Decidable (sidon S) := by unfold sidon; infer_instance

def covers (S T : F) (n : ℕ) : Prop := ∃ x∈S, ∃ y∈T, x+y=n

instance (S T : F) (n : ℕ) : Decidable (covers S T n) := by unfold covers; infer_instance

def choices (n : ℕ) (S : F) : List F := [S, insert n S]

def grow (k n : ℕ) (S T : F) : Bool :=
  match k with
  | 0 => true
  | k+1 => (choices n S).any fun a => (choices n T).any fun b =>
      decide (covers a b n ∧ sidon a ∧ sidon b) && grow k (n+1) a b

def pre (S : F) (n : ℕ) := S.filter (·<n)

theorem next_choice (S : F) (n : ℕ) : pre S (n+1) ∈ choices n (pre S n) := by
  by_cases h : n∈S
  · have e : pre S (n+1)=insert n (pre S n) := by
      ext x
      simp only [pre,mem_filter,mem_insert]
      by_cases hx : x=n
      · simp [hx,h]
      · simp [hx]; omega
    simp [choices,e]
  · have e : pre S (n+1)=pre S n := by
      ext x
      simp only [pre,mem_filter]
      by_cases hx : x=n
      · simp [hx,h]
      · have e : x<n+1 ↔ x<n := by omega
        rw [e]
    simp [choices,e]

theorem pre_sidon {S : F} (h : sidon S) (n : ℕ) : sidon (pre S n) := by
  intro a ha b hb c hc d hd
  exact h _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    _ (mem_filter.mp hc).1 _ (mem_filter.mp hd).1

theorem complete {S T : F} (hs : sidon S) (ht : sidon T) (k n : ℕ)
    (hc : ∀ i, n ≤ i → i < n+k → covers S T i) :
    grow k n (pre S n) (pre T n)=true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := hc n le_rfl (by omega)
    have hcov : covers (pre S (n+1)) (pre T (n+1)) n :=
      ⟨x,mem_filter.mpr ⟨hx,by omega⟩,y,mem_filter.mpr ⟨hy,by omega⟩,hxy⟩
    simp only [grow,List.any_eq_true, Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨_,next_choice S n,_,next_choice T n,⟨hcov,pre_sidon hs _,pre_sidon ht _⟩,
      ih (n+1) (fun i hi hj => hc i (by omega) (by omega))⟩

-- Checked by reduction in the kernel; no native_decide or external oracle.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem search_17 : grow 18 0 ∅ ∅=false := by decide +kernel

theorem cannot_cover_17 (S T : F) (hs : sidon S) (ht : sidon T) :
    ¬ (∀ n<18, covers S T n) := by
  intro h
  have yes := complete hs ht 18 0 (fun i _ hi => h i hi)
  simp [pre,search_17] at yes

def A : F := {0,1,3,9,13}
def B : F := {0,2,3,7,13}
def cross (S T : F) (n : ℕ) : ℕ :=
  ((S ×ˢ T).filter fun xy => xy.1+xy.2=n).card

theorem extremal : sidon A ∧ sidon B ∧
    (∀ n ∈ range 17, covers A B n) ∧ (∀ n ∈ range 27, cross A B n ≤ 3) := by
  decide +kernel

theorem cap_all (n : ℕ) : cross A B n ≤ 3 := by
  by_cases h : n<27
  · exact extremal.2.2.2 n (mem_range.mpr h)
  have ha : ∀ x∈A, x≤13 := by decide
  have hb : ∀ x∈B, x≤13 := by decide
  have e : ((A ×ˢ B).filter fun xy => xy.1+xy.2=n)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    have := ha x hx
    have := hb y hy
    change x+y=n at he
    omega
  simp [cross,e]

#print axioms cannot_cover_17
#print axioms extremal
#print axioms cap_all

end SidonEndpoint
