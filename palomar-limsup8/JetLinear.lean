module

public import Mathlib

@[expose] public section

/-! Integer linear forms used in the finite fourth-moment certificate. -/
namespace ETJets
open Finset

abbrev nvar := 1786
abbrev Idx := Fin nvar
abbrev Term := Idx × Int
abbrev Row := List Term
abbrev Vec := Vector Int nvar

def idOf (n : Nat) : Idx := Fin.ofNat nvar n

def valRow (x : Idx → ℝ) (r : Row) : ℝ :=
  (r.map fun p ↦ (p.2 : ℝ) * x p.1).sum

def valVec (x : Idx → ℝ) (v : Vec) : ℝ :=
  ∑ i : Idx, (v[i.val] : ℝ) * x i

def scaleRow (s : Int) (r : Row) : Row := r.map fun (i,z) ↦ (i,s*z)

@[simp] lemma valRow_nil (x : Idx → ℝ) : valRow x [] = 0 := rfl
@[simp] lemma valRow_cons (x : Idx → ℝ) (t : Term) (r : Row) :
    valRow x (t::r) = (t.2 : ℝ)*x t.1 + valRow x r := by simp [valRow]
@[simp] lemma valRow_append (x : Idx → ℝ) (a b : Row) :
    valRow x (a++b) = valRow x a + valRow x b := by simp [valRow]
@[simp] lemma valRow_scale (x : Idx → ℝ) (s : Int) (r : Row) :
    valRow x (scaleRow s r) = (s : ℝ)*valRow x r := by
  induction r with
  | nil => simp [scaleRow]
  | cons t r ih => rcases t with ⟨i,z⟩; simp [scaleRow] at *; rw [ih]; ring

def bump (v : Vec) (t : Term) : Vec := v.set t.1.val (v[t.1.val] + t.2)
def accumulate (v : Vec) (r : Row) : Vec := r.foldl bump v
def zeroVec : Vec := Vector.replicate nvar 0

lemma valVec_bump (x : Idx → ℝ) (v : Vec) (t : Term) :
    valVec x (bump v t) = valVec x v + (t.2 : ℝ)*x t.1 := by
  classical
  change (∑ i : Idx, (((bump v t)[i.val] : Int) : ℝ) * x i) = _
  have he (i : Idx) : (((bump v t)[i.val] : Int) : ℝ) * x i =
      (v[i.val] : ℝ)*x i + (if i=t.1 then (t.2 : ℝ)*x t.1 else 0) := by
    by_cases h : i=t.1
    · subst i
      simp [bump,Vector.getElem_set, add_mul]
    · have hn : t.1.val ≠ i.val := fun e ↦ h (Fin.ext e.symm)
      simp [bump,Vector.getElem_set,h,hn]
  simp_rw [he]
  simp [valVec, Finset.sum_add_distrib]

lemma valVec_accumulate (x : Idx → ℝ) (v : Vec) (r : Row) :
    valVec x (accumulate v r) = valVec x v + valRow x r := by
  induction r generalizing v with
  | nil => simp [accumulate]
  | cons t r ih =>
    change valVec x (accumulate (bump v t) r) = _
    rw [ih,valVec_bump,valRow_cons]; ring

lemma valVec_zero (x : Idx → ℝ) : valVec x zeroVec = 0 := by
  simp [valVec,zeroVec]

def compress (r : Row) : Vec := accumulate zeroVec r

lemma val_compress (x : Idx → ℝ) (r : Row) : valVec x (compress r) = valRow x r := by
  simp [compress,valVec_accumulate,valVec_zero]

/-- Upper bound on a linear form when index zero is the constant coordinate. -/
def maxVal (B : Int) (v : Vec) : Int :=
  (List.ofFn (fun i : Idx ↦ if i.val=0 then v[i.val] else B * |v[i.val]|)).sum

lemma valVec_le (x : Idx → ℝ) (v : Vec) {B : Int} (h0 : x 0=1)
    (hb : ∀ i : Idx, i ≠ 0 → |x i| ≤ (B:ℝ)) :
    valVec x v ≤ (maxVal B v : ℝ) := by
  classical
  have h (i : Idx) : (v[i.val] : ℝ)*x i ≤
      ((if i.val=0 then v[i.val] else B * |v[i.val]| : Int) : ℝ) := by
    by_cases hi : i=0
    · subst i; simp [h0]
    · have hn : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [hn, ↓reduceIte, Int.cast_mul, Int.cast_abs]
      calc _ ≤ |(v[i.val] : ℝ)*x i| := le_abs_self _
           _ ≤ _ := by rw [abs_mul,mul_comm (B:ℝ)]; gcongr; exact hb i hi
  rw [valVec,maxVal,List.sum_ofFn,Int.cast_sum]
  exact sum_le_sum (fun i _ ↦ h i)

end ETJets
