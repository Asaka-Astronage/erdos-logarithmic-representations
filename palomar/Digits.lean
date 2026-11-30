module

public import FiniteStage

@[expose] public section

namespace LogBound
open Finset
open scoped Pointwise
noncomputable section
set_option maxRecDepth 6000

/-- First list the horizontal coordinates, then the vertical coordinates. -/
def flatten {p : ℕ} : Space p ≃+ (Fin 32 → ZMod p) where
  toFun z := Fin.addCases (m := 16) (n := 16) (fun i ↦ (z i).1) (fun i ↦ (z i).2)
  invFun f i := (f (i.castAdd 16),f (i.natAdd 16))
  left_inv z := by funext i; simp only [Fin.addCases_left, Fin.addCases_right, Prod.mk.eta]
  right_inv f := by
    funext i
    refine Fin.addCases (m := 16) (n := 16) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right]
  map_add' x y := by
    funext i
    refine Fin.addCases (m := 16) (n := 16) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Prod.fst_add, Prod.snd_add]

def residueFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun a := ⟨a.val,a.val_lt⟩
  invFun b := b.val
  left_inv := ZMod.natCast_zmod_val
  right_inv b := Fin.ext (ZMod.val_natCast_of_lt b.isLt)

def encode (p : ℕ) [NeZero p] : Space p ≃ ZMod (p^32) :=
  flatten.toEquiv |>.trans (Equiv.piCongrRight (fun _ ↦ residueFin p))
    |>.trans finFunctionFinEquiv |>.trans (residueFin (p^32)).symm

theorem encode_formula {p : ℕ} [NeZero p] (x : Space p) :
    encode p x = ((∑ i : Fin 32, (flatten x i).val * p^i.val : ℕ) : ZMod (p^32)) := rfl

/-- The bit at the top digit contributes zero modulo p^32. -/
def overflows (p : ℕ) := (univ : Finset (Fin 32 → Fin 2)).image
  (fun e ↦ ((∑ i : Fin 32, (e i).val * p^(i.val+1) : ℕ) : ZMod (p^32)))

theorem card_overflows (p : ℕ) : (overflows p).card ≤ 2^32 :=
  card_image_le.trans (by simp)

theorem zero_overflow (p : ℕ) : 0 ∈ overflows p := by
  exact mem_image.mpr ⟨fun _ ↦ 0,mem_univ _,by simp⟩

theorem encode_add {p : ℕ} [NeZero p] (x y : Space p) :
    ∃ h ∈ overflows p, encode p x + encode p y = encode p (x+y) + h := by
  let X (i : Fin 32) := (flatten x i).val
  let Y (i : Fin 32) := (flatten y i).val
  let bits (i : Fin 32) : Fin 2 := ⟨(X i+Y i)/p,by
    have hh := LogBoundCore.overflow_bit (NeZero.pos p) (flatten x i).val_lt (flatten y i).val_lt
    dsimp only [X,Y]
    omega⟩
  refine ⟨_,mem_image.mpr ⟨bits,mem_univ _,rfl⟩,?_⟩
  simp only [encode_formula, map_add, Pi.add_apply, ZMod.val_add, ← Nat.cast_add]
  exact congrArg (fun n : ℕ ↦ (n : ZMod (p^32))) (LogBoundCore.digit_overflow p X Y)

def labels {p : ℕ} [NeZero p] (U : Finset (Space p)) :=
  U.map (encode p).toEmbedding - overflows p

theorem labels_cover {p : ℕ} [NeZero p] (U : Finset (Space p)) (hu : U+U = univ) :
    labels U + labels U = univ := by
  classical
  apply eq_univ_of_forall
  intro t
  have hv : (encode p).symm t ∈ U+U := hu ▸ mem_univ _
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hv
  obtain ⟨h,hh,hs⟩ := encode_add x y
  rw [hxy,Equiv.apply_symm_apply] at hs
  exact mem_add.mpr ⟨encode p x - 0, mem_sub.mpr
    ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,_,zero_overflow _,rfl⟩,
    encode p y - h,mem_sub.mpr ⟨_,mem_map.mpr ⟨y,hy,rfl⟩,_,hh,rfl⟩,by
      linear_combination (norm := abel) hs⟩

#print axioms encode_add
#print axioms labels_cover
end
end LogBound
