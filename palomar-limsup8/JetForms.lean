module

public import JetData

@[expose] public section

namespace ETJets

abbrev Pt := Nat × Nat

def pTerms (k : Nat) : List Pt := (List.range (k/2+1)).map fun i ↦ (i,k-i)
def hTerms (g : Nat) : List Pt := (List.range ((32-g)/2+1)).map fun j ↦ (g+j,j)
def multiplicity (p : Pt) : Int := if p.1=p.2 then 1 else 2
def ci (i : Nat) : Int := 125 * (Nat.choose (2*i) i : Int) * 4^(32-i)
def unitN : Int := 125*4^32
def squareN : Int := (unitN^2 / 125)*134

def offset (k : Nat) : Nat := 1 + ((List.range k).map fun t ↦
  let n:=t/2+1
  n*(n+1)/2).sum

def address (p q : Pt) : Idx :=
  let a := min p.1 p.2
  let b := min q.1 q.2
  let j := max a b
  idOf (offset (p.1+p.2) + j*(j+1)/2 + min a b)

def polar (ts : List (Pt × Int)) (slot : Pt → Pt → Idx) : Row :=
  ts.flatMap fun (p,x) ↦ ts.map fun (q,y) ↦ (slot p q, x*y)

def testRow (b : Nat) (v : List Int) : Row :=
  if b≤32 then polar ((pTerms b).zip v) address
  else
    let g := b-33
    let ts := (hTerms g).zip v
    let mean := if g=0 then (ts.map fun (p,z) ↦ z*ci p.1).sum else 0
    (0, -(mean^2)) :: polar ts (fun (i,j) (u,v) ↦ address (i,v) (j,u))

def equalityRow (k : Nat) : Row :=
  (0,-squareN) :: polar ((pTerms k).map fun p ↦ (p,multiplicity p)) address

def traceRow : Row :=
  (0, squareN * 32 * 32^32) ::
  (List.range 33).flatMap fun k ↦
    (pTerms k).map fun p ↦ (address p p, -(multiplicity p * 31^k * 32^(32-k)))

/-- The natural bound is less than 100 in the unscaled moment units. -/
def entryBound : Int := 100*unitN^2

structure FiniteModel where
  x : Idx → ℝ
  constant : x 0 = 1
  bound : ∀ i : Idx, i ≠ 0 → |x i| ≤ (entryBound : ℝ)
  productGram : ∀ b < 66, ∀ v, 0 ≤ valRow x (testRow b v)
  squareCoeff : ∀ k < 33, valRow x (equalityRow k) = 0
  traceBound : 0 ≤ valRow x traceRow

lemma flat_nonneg {α : Type*} (x : Idx → ℝ) (l : List α) (f : α → Row)
    (h : ∀ a ∈ l, 0 ≤ valRow x (f a)) : 0 ≤ valRow x (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,valRow_append]
    exact add_nonneg (h a (by simp)) (ih (fun b hb ↦ h b (by simp [hb])))

def box (b : Nat) (vv : List (List Int)) : Row := vv.flatMap (testRow b)

lemma box_nonneg (M : FiniteModel) (b : Nat) (hb : b<66) (vv : List (List Int)) :
    0 ≤ valRow M.x (box b vv) :=
  flat_nonneg _ _ _ fun v _ ↦ M.productGram b hb v

def denL : Int := 100000000
def gramScale : Int := 4*32^32
def traceScale : Int := 4*(denL^2 / 50)

end ETJets
