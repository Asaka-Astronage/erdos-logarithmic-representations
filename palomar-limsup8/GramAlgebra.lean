module

public import JetKernel
public import Mean

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace ETJets

variable {Ω : Type*} [TopologicalSpace Ω]
abbrev Test (Ω : Type*) [TopologicalSpace Ω] := C(Ω,ℝ)
abbrev Wave (Ω : Type*) [TopologicalSpace Ω] := C(Ω,ℂ)

def pairing (f g : Wave Ω) : Test Ω :=
  ⟨fun x ↦ (f x).re*(g x).re + (f x).im*(g x).im, by fun_prop⟩

@[simp] lemma pairing_apply (f g : Wave Ω) (x : Ω) :
    pairing f g x = (f x).re*(g x).re + (f x).im*(g x).im := rfl

lemma diag_norm (f : Wave Ω) (x : Ω) : pairing f f x = ‖f x‖^2 := by
  simp [pairing,Complex.sq_norm,Complex.normSq_apply]

lemma pairing_sym (f g : Wave Ω) : pairing f g = pairing g f := by
  ext x
  simp [mul_comm]
lemma pairing_add (f g h : Wave Ω) : pairing (f+g) h = pairing f h + pairing g h := by
  ext x
  simp [pairing,add_mul]
  ring
lemma pairing_real (w : ℝ) (f g : Wave Ω) : pairing (w • f) g = w • pairing f g := by
  ext x
  simp [pairing,smul_eq_mul]
  ring
lemma pairing_zero (g : Wave Ω) : pairing 0 g = 0 := by ext; simp
lemma pairing_one (f : Wave Ω) (x : Ω) : pairing f 1 x = (f x).re := by simp

structure State (Ω : Type*) [TopologicalSpace Ω] where
  E : Test Ω →ₗ[ℝ] ℝ
  pos : ∀ (u : Test Ω), (∀ x, 0 ≤ u x) → 0 ≤ E u
  mass : E 1 ≤ 1

def State.inner (S : State Ω) (f g : Wave Ω) := S.E (pairing f g)

lemma State.energy (S : State Ω) (f : Wave Ω) : 0 ≤ S.inner f f :=
  S.pos _ fun x ↦ (diag_norm f x).symm ▸ sq_nonneg _

lemma State.sub_variance (S : State Ω) (f : Wave Ω) :
    S.inner f 1 ^ 2 ≤ S.inner f f := by
  let c := S.inner f 1
  have h := S.energy (f+(-c) • 1)
  have hone : pairing (1 : Wave Ω) 1 = 1 := by ext; simp
  unfold inner at h
  have eq₁ : pairing f (f+(-c) • 1) = pairing f f+(-c) • pairing f 1 := by
    rw [pairing_sym f (f+_),pairing_add,pairing_real,pairing_sym (1 : Wave Ω) f]
  have eq₂ : pairing (1 : Wave Ω) (f+(-c) • 1) = pairing f 1+(-c) • 1 := by
    rw [pairing_sym (1 : Wave Ω) (f+_),pairing_add,pairing_real,hone]
  rw [pairing_add,pairing_real,eq₁,eq₂] at h
  simp only [map_add,map_smul,smul_eq_mul] at h
  change c^2 ≤ S.E (pairing f f)
  change S.E (pairing f f) + -c*c + -c*(c + -c*S.E 1) ≥ 0 at h
  nlinarith only [h,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr S.mass)]

def weighted (v : Pt → Wave Ω) (ts : List (Pt×Int)) :=
  (ts.map fun (p,x) ↦ (x:ℝ) • v p).sum

lemma State.eval_weighted (S : State Ω) (v : Pt → Wave Ω) (ts : List (Pt×Int)) (g : Wave Ω) :
    S.inner (weighted v ts) g = (ts.map fun (p,x) ↦ (x:ℝ)*S.inner (v p) g).sum := by
  induction ts with
  | nil => simp [weighted,inner,pairing_zero]
  | cons a ts ih =>
    obtain ⟨p,x⟩ := a
    change S.E (pairing ((x:ℝ) • v p+weighted v ts) g) = _
    rw [pairing_add,pairing_real,map_add,map_smul]
    simp only [List.map_cons,List.sum_cons,smul_eq_mul]
    rw [← ih]
    rfl

lemma mul_list_sum (a : ℝ) (l : List ℝ) : a*l.sum = (l.map (fun t ↦ a*t)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [mul_add,ih]

lemma State.eval_gram (S : State Ω) (v : Pt → Wave Ω) (ts : List (Pt×Int)) :
    S.inner (weighted v ts) (weighted v ts) = quad ts (fun p q ↦ S.inner (v p) (v q)) := by
  rw [S.eval_weighted]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨p,x⟩ _
  dsimp only
  have he : S.inner (v p) (weighted v ts) = S.inner (weighted v ts) (v p) := congrArg S.E (pairing_sym ..)
  rw [he,S.eval_weighted,mul_list_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q,y⟩ _
  simp [inner,pairing_sym (v q) (v p),mul_assoc]

def products (a : ℕ → Wave Ω) (p : Pt) := a p.1 * a p.2
def mixed (a : ℕ → Wave Ω) (p : Pt) := a p.1 * star (a p.2)

lemma crossed_pairing (a : ℕ → Wave Ω) (p q : Pt) :
    pairing (mixed a p) (mixed a q) = pairing (products a (p.1,q.2)) (products a (p.2,q.1)) := by
  ext x
  simp [pairing,mixed,products,Complex.mul_re,Complex.mul_im]
  ring

lemma mixed_diagonal (a : ℕ → Wave Ω) (i : ℕ) :
    pairing (mixed a (i,i)) 1 = pairing (a i) (a i) := by
  ext x
  simp [pairing,mixed,Complex.mul_re]
end ETJets
