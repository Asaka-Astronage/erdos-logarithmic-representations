import Mathlib

namespace FiniteShifts

open Finset

def cross (A B : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun p => p.1+p.2=n

def weak (S : Finset ℕ) : Prop :=
  ∀ x∈S,∀ y∈S,∀ u∈S,∀ v∈S,x<y → u<v → x+y=u+v → x=u

theorem mem_cross {x y n : ℕ} {A B : Finset ℕ} :
    (x,y)∈cross A B n ↔ x∈A ∧ y∈B ∧ x+y=n := by simp [cross,and_assoc]

theorem shift_weak {A B S : Finset ℕ} {f : ℕ → ℕ} {t : ℤ}
    (left : S⊆A) (right : ∀ x∈S,f x∈B)
    (constant : ∀ x∈S,(f x:ℤ)-(x:ℤ)=t)
    (cap : ∀ n,(cross A B n).card≤3) : weak S := by
  intro x hx y hy u hu v hv xy uv sum
  by_contra ne
  have c₁:=constant x hx; have c₂:=constant y hy
  have c₃:=constant u hu; have c₄:=constant v hv
  let n:=x+f y
  let R : Finset (ℕ × ℕ) := {(x,f y),(y,f x),(u,f v),(v,f u)}
  have hR : R⊆cross A B n := by
    intro p hp
    simp only [R,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem_cross.mpr ⟨left hx,right y hy,rfl⟩
    · exact mem_cross.mpr ⟨left hy,right x hx,by dsimp [n]; omega⟩
    · exact mem_cross.mpr ⟨left hu,right v hv,by dsimp [n]; omega⟩
    · exact mem_cross.mpr ⟨left hv,right u hu,by dsimp [n]; omega⟩
  have cn : R.card=4 := by
    simp [R,show u≠v by omega,show y≠v by omega,show y≠u by omega,
      show x≠u by omega,show x≠v by omega,show x≠y by omega]
  have := (card_le_card hR).trans (cap n)
  omega

theorem two_starts {S : Finset ℕ} (w : weak S) {h x y : ℕ}
    (positive : 0<h) (lt : x<y) (hx : x∈S) (hxh : x+h∈S)
    (hy : y∈S) (hyh : y+h∈S) : y=x+h := by
  by_contra no
  by_cases order : x+h<y
  · have := w x hx (y+h) hyh (x+h) hxh y hy (by omega) order (by omega)
    omega
  · have := w x hx (y+h) hyh y hy (x+h) hxh (by omega) (by omega) (by omega)
    omega

theorem diff_cap {S : Finset ℕ} (w : weak S) {h : ℕ} (positive : 0<h) :
    (S.filter fun x => x+h∈S).card≤2 := by
  let D:=S.filter fun x => x+h∈S
  change D.card≤2
  by_cases ne : D.Nonempty
  · let x:=D.min' ne
    have base : x∈D:=min'_mem _ _
    have base' := mem_filter.mp base
    have small : D⊆{x,x+h} := by
      intro y hy
      have le : x≤y := min'_le _ _ hy
      have hy':=mem_filter.mp hy
      by_cases eq : x=y
      · simp [eq]
      · have := two_starts w positive (by omega : x<y) base'.1 base'.2 hy'.1 hy'.2
        simp [this]
    have bound : ({x,x+h} : Finset ℕ).card≤2 := by
      simpa using (card_insert_le x ({x+h} : Finset ℕ))
    exact (card_le_card small).trans bound
  · simp [not_nonempty_iff_eq_empty.mp ne]

def unordered (A : Finset ℕ) (n : ℕ) := (cross A A n).filter fun p => p.1≤p.2

theorem disjoint_cross {A P Q : Finset ℕ} (pA : P⊆A) (qA : Q⊆A) (apart : Disjoint P Q) (n : ℕ) :
    (cross P Q n).card≤(unordered A n).card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (min p.1 p.2,max p.1 p.2))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hs⟩:=mem_cross.mp hp
    by_cases ord : x≤y
    · exact mem_filter.mpr ⟨by simpa [min_eq_left ord,max_eq_right ord] using
        (mem_cross.mpr ⟨pA hx,qA hy,hs⟩ : (x,y)∈cross A A n),by dsimp; omega⟩
    · have yo : y≤x := by omega
      exact mem_filter.mpr ⟨by simpa [min_eq_right yo,max_eq_left yo] using
        (mem_cross.mpr ⟨qA hy,pA hx,by omega⟩ : (y,x)∈cross A A n),by dsimp; omega⟩
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq eq
    have lo:=congrArg Prod.fst eq
    have hi:=congrArg Prod.snd eq
    change min x y=min u v at lo
    change max x y=max u v at hi
    have hx := (mem_cross.mp hp).1
    have hv := (mem_cross.mp hq).2.1
    have ne : x≠v := by rintro rfl; exact (disjoint_left.mp apart) hx hv
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def starts (A : Finset ℕ) (t k : ℕ) := A.filter fun s => s+t∈A ∧ (s/t)%2=k

theorem neighboring_starts {A : Finset ℕ} {t : ℕ} (pos : 0<t) (k : ℕ)
    (cap : ∀ n,(unordered A n).card≤3) : weak (starts A t k) := by
  let S:=starts A t k
  let f (x:ℕ):=x+t
  let Q:=S.image f
  have sa : S⊆A := filter_subset _ _
  have qa : Q⊆A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    exact (mem_filter.mp hx).2.1
  have dis : Disjoint S Q := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨s,hs,rfl⟩:=mem_image.mp h
    have e:=(mem_filter.mp hz).2.2
    have e':=(mem_filter.mp hs).2.2
    change (s+t)/t%2=k at e
    rw [Nat.add_div_right s pos] at e
    omega
  apply shift_weak (A:=S) (B:=Q) (f:=f) (t:=(t:ℤ)) (fun _ h => h)
    (fun _ h => mem_image_of_mem _ h)
  · intro x _; dsimp [f]; omega
  · intro n; exact (disjoint_cross sa qa dis n).trans (cap n)

#print axioms shift_weak
#print axioms diff_cap
#print axioms neighboring_starts
end FiniteShifts
