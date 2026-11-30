module

public import JetLinear

@[expose] public section
namespace ETJets

def insertTerm (p : Term) : Row → Row
  | [] => [p]
  | q::qs => if p.1=q.1 then (p.1,p.2+q.2)::qs else p::q::qs

def orderRow (r : Row) : Row :=
  (r.mergeSort (fun p q ↦ decide (p.1 ≤ q.1))).foldr insertTerm []

lemma val_insert (x : Idx → ℝ) (p : Term) (r : Row) :
    valRow x (insertTerm p r) = (p.2:ℝ)*x p.1 + valRow x r := by
  cases r with
  | nil => simp [insertTerm]
  | cons q qs =>
    by_cases hp : p.1=q.1 <;> simp [insertTerm,hp,add_mul] <;> ring

lemma val_foldInsert (x : Idx → ℝ) (r : Row) :
    valRow x (r.foldr insertTerm []) = valRow x r := by
  induction r with
  | nil => rfl
  | cons t r ih => simp [val_insert,ih]

lemma val_order (x : Idx → ℝ) (r : Row) : valRow x (orderRow r) = valRow x r := by
  rw [orderRow,val_foldInsert,valRow,valRow]
  apply List.Perm.sum_eq
  exact (List.mergeSort_perm _ _).map _

def rowUpper (B : Int) (r : Row) : Int :=
  (r.map fun (i,z) ↦ if i=0 then z else B*|z|).sum

lemma valRow_le (x : Idx → ℝ) (r : Row) {B : Int} (h0 : x 0=1)
    (hb : ∀ i : Idx, i≠0 → |x i|≤(B:ℝ)) : valRow x r ≤ (rowUpper B r : ℝ) := by
  induction r with
  | nil => simp [rowUpper]
  | cons t r ih =>
    obtain ⟨i,z⟩ := t
    have h : (z:ℝ)*x i ≤ ((if i=0 then z else B*|z| : Int) : ℝ) := by
      by_cases hi : i=0
      · simp [hi,h0]
      · simp only [hi,↓reduceIte,Int.cast_mul,Int.cast_abs]
        calc _ ≤ |(z:ℝ)*x i| := le_abs_self _
             _ ≤ _ := by rw [abs_mul,mul_comm (B:ℝ)]; gcongr; exact hb i hi
    simpa [rowUpper] using add_le_add h ih

def pack : Nat → Nat → Row → Row
  | 0, _, [] => []
  | 0, _, t::r => [(t.1, t.2 + (r.map Prod.snd).sum)]
  | _+1, _, [] => []
  | d+1, lo, t::r =>
    let l := t::r
    let m := lo+2^d
    pack d lo (l.filter (fun p ↦ decide (p.1.val < m))) ++
      pack d m (l.filter (fun p ↦ !decide (p.1.val < m)))

lemma val_filter_split (x : Idx → ℝ) (l : Row) (f : Term → Bool) :
    valRow x (l.filter f) + valRow x (l.filter fun t ↦ !f t) = valRow x l := by
  induction l with
  | nil => simp
  | cons t l ih => cases h : f t <;> simp [h] <;> linarith

lemma val_same (x : Idx → ℝ) (i : Idx) (r : Row) (h : ∀ t∈r, t.1=i) :
    valRow x r = ((r.map Prod.snd).sum:Int)*x i := by
  induction r with
  | nil => simp
  | cons t r ih =>
    have ht:=h t (by simp)
    have hr:=ih (fun z hz ↦ h z (by simp [hz]))
    simp [hr,ht,add_mul]

lemma val_pack (x : Idx → ℝ) (d lo : Nat) (l : Row)
    (h : ∀ t∈l, lo ≤ t.1.val ∧ t.1.val < lo+2^d) :
    valRow x (pack d lo l) = valRow x l := by
  induction d generalizing lo l with
  | zero =>
    cases l with
    | nil => rfl
    | cons t l =>
      have ht:=h t (by simp)
      have hh (p) (hp : p ∈ l) : p.1=t.1 := by
        have := h p (by simp [hp]); apply Fin.ext; simp only [pow_zero] at *; omega
      simp [pack,val_same x t.1 l hh,add_mul]
  | succ d ih =>
    cases l with
    | nil => rfl
    | cons t l =>
      rw [pack,valRow_append,ih,ih]
      · apply val_filter_split
      · intro p hp
        obtain ⟨hm,ht⟩:=List.mem_filter.mp hp
        have := h p hm
        simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_lt] at ht
        rw [pow_succ] at this
        omega
      · intro p hp
        obtain ⟨hm,ht⟩:=List.mem_filter.mp hp
        exact ⟨(h p hm).1, of_decide_eq_true ht⟩

def sparse (l : Row) := pack 11 0 l
lemma val_sparse (x : Idx → ℝ) (l : Row) : valRow x (sparse l) = valRow x l := by
  apply val_pack
  intro t _
  exact ⟨Nat.zero_le _, lt_of_lt_of_le t.1.isLt (by decide)⟩

end ETJets
