module

public import Mathlib

@[expose] public section

/-! 三項モーメント曲線の障害に使う代数恒等式と、零和重みでの表現数下界。 -/

namespace Stage3

section Identities
variable {F : Type*} [CommRing F]

/-- 二点の三次の Newton 恒等式。 -/
theorem two_newton (u v : F) :
    2 * (u^3+v^3) = 3*(u+v)*(u^2+v^2) - (u+v)^3 := by ring

/-- 重み a,a,b の表現なら、単独のパラメータ t が消去三次式の根になる。 -/
theorem repeated_cubic (a b u v t : F) :
    let X := a*(u+v) + b*t
    let Y := a*(u^2+v^2) + b*t^2
    let Z := a*(u^3+v^3) + b*t^3
    2*a^2*(Z-b*t^3) - 3*a*(X-b*t)*(Y-b*t^2) + (X-b*t)^3 = 0 := by
  dsimp
  ring

/-- 二原子の中心二次・三次モーメントから分岐曲面の方程式を回収する。 -/
theorem two_atom_branch (r s u v : F) :
    let W := r+s
    let X := r*u+s*v
    let Y := r*u^2+s*v^2
    let Z := r*u^3+s*v^3
    let Q := W*Y-X^2
    let V := W^2*Z-3*W*X*Y+2*X^3
    r*s*V^2 = (r-s)^2*Q^3 := by
  dsimp
  ring

/-- 同じ総重みでは分岐定数が一致しうる二通りのラベルを与える因数分解。 -/
theorem branch_label_factor (w r s : F) :
    (w-2*r)^2*(s*(w-s)) - (w-2*s)^2*(r*(w-r)) =
      w^2*(s-r)*(w-r-s) := by ring

/-- 逆元曲線で使う多項式族の Wronskian。 -/
theorem inverse_pencil (x s k : F) :
    x*(3*x^2+12*x+s) - (x^3+6*x^2+s*x-2*k) = 2*(x^3+3*x^2+k) := by ring
end Identities

section Counts
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

abbrev Vec (F : Type*) := F × F × F

def point (a : F) (h : Vec F) (t : F) : Vec F :=
  (a*t+h.1, a*t^2+h.2.1, a*t^3+h.2.2)

def ordered (A : Finset (Vec F)) (z : Vec F) : Finset (Vec F × Vec F × Vec F) :=
  (A ×ˢ (A ×ˢ A)).filter fun q => q.1 + q.2.1 + q.2.2 = z

/-- 三つの重みの和が零なら、平行移動が異なっていても一つの和に体の濃度だけ
    異なる順序組が集まる。 -/
theorem zero_weight_triples (A : Finset (Vec F)) (a b c : F) (h j k : Vec F)
    (ha : a ≠ 0) (hs : a+b+c=0)
    (hA : ∀ t, point a h t ∈ A)
    (hB : ∀ t, point b j t ∈ A)
    (hC : ∀ t, point c k t ∈ A) :
    Fintype.card F ≤ (ordered A (h+j+k)).card := by
  classical
  let f (t : F) := (point a h t, point b j t, point c k t)
  have hi : Function.Injective f := by
    intro t u e
    have he := congrArg (fun q : Vec F × Vec F × Vec F => q.1.1) e
    change a*t+h.1 = a*u+h.1 at he
    exact mul_left_cancel₀ ha (add_right_cancel he)
  have hsub : Finset.univ.image f ⊆ ordered A (h+j+k) := by
    intro q hq
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hA t, Finset.mem_product.mpr ⟨hB t, hC t⟩⟩, ?_⟩
    ext <;> simp [f, point] <;>
      first | linear_combination t * hs | linear_combination t^2 * hs | linear_combination t^3 * hs
  simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hsub
end Counts

scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def shifted11 : List (Vec (ZMod 11)) := do
  let (w, h) ← ([(1, (0,0,0)), (2, (1,0,0)), (3, (0,0,1))] :
    List (ZMod 11 × Vec (ZMod 11)))
  let t ← List.range 11
  pure (point w h t)

/-- 三曲線 C, (1,0,0)+2C, (0,0,1)+3C の F₁₁ における具体的な穴。 -/
theorem shifted11_hole (a b d : Vec (ZMod 11))
    (ha : a ∈ shifted11) (hb : b ∈ shifted11) (hd : d ∈ shifted11) :
    a+b+d ≠ (4,2,5) := by
  have checked : shifted11.all (fun i => shifted11.all (fun j =>
      decide ((4,2,5) - i - j ∉ shifted11))) = true := by
    set_option maxRecDepth 10000 in
    set_option maxHeartbeats 3000000 in
    decide
  have noPair : ∀ i ∈ shifted11, ∀ j ∈ shifted11,
      (4,2,5) - i - j ∉ shifted11 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using checked
  intro e
  apply noPair a ha b hb
  have h : (4,2,5) - a - b = d := by rw [← e]; abel
  simpa only [h] using hd

#print axioms two_newton
#print axioms repeated_cubic
#print axioms two_atom_branch
#print axioms branch_label_factor
#print axioms inverse_pencil
#print axioms zero_weight_triples
#print axioms shifted11_hole
end Stage3
