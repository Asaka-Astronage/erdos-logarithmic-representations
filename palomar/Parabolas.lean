module

public import Counting

@[expose] public section

namespace LogBound

open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Moving through a square class avoids any specified set of fewer than |K|/2 values. -/
private theorem avoid_sq_class (a : K) (ha : a ≠ 0) (bad : Finset K)
    (h : 2 * bad.card < Fintype.card K) : ∃ x : K, a*x^2 ∉ bad := by
  by_contra! hn
  have hh := card_le_of_fibers (univ : Finset K) bad (fun x ↦ a*x^2) 2
    (fun x _ ↦ hn x) (fun z _ ↦ by
      apply LogBoundCore.line_branch _ 0 z 1 0 a 0 ha (Or.inl one_ne_zero)
      intro t ht
      simpa using (mem_filter.mp ht).2.symm)
  simp only [card_univ] at hh
  omega

/-- The two square classes, including zero in the first alternative. -/
private theorem square_or_scaled (a : K) (ha : ¬ IsSquare a) (w : K) :
    (∃ t : K, w = t^2) ∨ ∃ t : K, w = a*t^2 := by
  by_cases hw : IsSquare w
  · obtain ⟨t, ht⟩ := hw
    exact Or.inl ⟨t, by simpa [pow_two] using ht⟩
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  have w0 : w ≠ 0 := fun h ↦ hw (h ▸ IsSquare.zero)
  have hm : quadraticChar K (w/a) = 1 := by
    have h := congrArg (quadraticChar K) (div_mul_cancel₀ w a0)
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hw] at h
    linarith
  obtain ⟨t,ht⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero w0 a0)).mp hm
  exact Or.inr ⟨t, by rw [div_eq_iff a0] at ht; rw [ht]; ring⟩

def planeRow (s : Finset K) (k : K) : Finset (K × K) :=
  univ.filter (fun z ↦ ∃ a ∈ s, z.2 = a*z.1^2+k)

@[simp] theorem mem_planeRow {s : Finset K} {k : K} {z : K × K} :
    z ∈ planeRow s k ↔ ∃ a ∈ s, z.2 = a*z.1^2+k := by simp [planeRow]

/-- These properties are shared by all translates of the three-parabola row. -/
structure RowBasis (s : Finset K) : Prop where
  small : s.card ≤ 3
  nonzero : ∀ a ∈ s, a ≠ 0
  pair_ne : ∀ a ∈ s, ∀ b ∈ s, a+b ≠ 0
  covers : ∀ h y : K, ∃ a ∈ s, ∃ b ∈ s, ∃ x : K, a*x^2+b*(h-x)^2 = y

/-- Construction of the three slopes in §3, also for arbitrary vertical translates. -/
theorem three_parabolas (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ s : Finset (ZMod p), RowBasis s := by
  let K := ZMod p
  have nz (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn'] at hh
    omega
  have h2 : (2 : K) ≠ 0 := nz 2 (by decide) (by omega)
  have h3 : (3 : K) ≠ 0 := nz 3 (by decide) (by omega)
  have hc : ringChar K ≠ 2 := by change ringChar (ZMod p) ≠ 2; rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := K) hc
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  let bad : Finset K := {0, -1, -3, -1/3}
  have badcard : bad.card ≤ 4 := by
    dsimp [bad]
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨x, hx⟩ := avoid_sq_class a a0 bad (by change 2*bad.card < Fintype.card (ZMod p); rw [ZMod.card]; omega)
  let w := a*x^2
  change w ∉ bad at hx
  simp [bad] at hx
  obtain ⟨w0, wm1, wm3, wmthird⟩ := hx
  have ns : ¬IsSquare w := by
    have x0 : x ≠ 0 := fun h ↦ w0 (by simp [w,h])
    have hh : quadraticChar K w = -1 := by
      simp [w, map_mul, quadraticChar_sq_one' x0, quadraticChar_neg_one_iff_not_isSquare.mpr ha]
    exact quadraticChar_neg_one_iff_not_isSquare.mp hh
  let A := 1+w
  have A0 : A ≠ 0 := by dsimp [A]; exact fun h ↦ wm1 (by linear_combination h)
  let q := 2*w/A
  have q0 : q ≠ 0 := div_ne_zero (mul_ne_zero h2 w0) A0
  have oneq : 1+q ≠ 0 := by
    intro h
    apply wmthird
    dsimp [q] at h
    field_simp [A0] at h
    apply (eq_div_iff h3).mpr
    dsimp [A] at h
    linear_combination h
  have wq : w+q ≠ 0 := by
    intro h
    apply wm3
    dsimp [q] at h
    field_simp [A0] at h
    apply add_eq_zero_iff_eq_neg.mp
    apply (mul_eq_zero.mp (_ : w * (w+3) = 0)).resolve_left w0
    dsimp [A] at h
    linear_combination h
  refine ⟨{1,w,q}, ?_⟩
  constructor
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  · simp [w0, q0]
  · have ww : w+w ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 w0
    have qq : q+q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 q0
    have oo : (1:K)+1 ≠ 0 := by norm_num; exact h2
    have ow : 1+w ≠ 0 := A0
    simp [oo, ow, oneq, wq, ww, qq, add_comm w 1, add_comm q 1, add_comm q w]
  · intro h y
    let m := w*h^2/A
    rcases square_or_scaled w ns ((y-m)/A) with ⟨t,ht⟩ | ⟨t,ht⟩
    · refine ⟨1, by simp, w, by simp, w*h/A+t, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,A]
      field_simp [show 1+w ≠ 0 from A0]
      ring
    · refine ⟨q, by simp, q, by simp, h/2+A*t/2, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+w*t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,q,A]
      field_simp [h2, show 1+w ≠ 0 from A0]
      ring

/-- Each ordered pair of branches contributes at most two first summands. -/
theorem row_reps (s : Finset K) (hs : RowBasis s) (l r : K) (v : K × K) :
    1 ≤ reps (planeRow s l) (planeRow s r) v ∧
    reps (planeRow s l) (planeRow s r) v ≤ 18 := by
  classical
  obtain ⟨h,y⟩ := v
  let S := summands (planeRow s l) (planeRow s r) (h,y)
  constructor
  · obtain ⟨a,ha,b,hb,x,hx⟩ := hs.covers h (y-l-r)
    apply Finset.card_pos.mpr
    refine ⟨(x,a*x^2+l), mem_summands.mpr ⟨mem_planeRow.mpr ⟨a,ha,rfl⟩, ?_⟩⟩
    exact mem_planeRow.mpr ⟨b,hb,by change y-(a*x^2+l)=b*(h-x)^2+r; linear_combination -hx⟩
  · let roots (a b : K) := univ.filter (fun x : K ↦ a*x^2+b*(h-x)^2 = y-l-r)
    let points (ab : K × K) := (roots ab.1 ab.2).image (fun x ↦ (x,ab.1*x^2+l))
    have sub : S ⊆ (s ×ˢ s).biUnion points := by
      rintro ⟨x,z⟩ hz
      obtain ⟨hz1,hz2⟩ := mem_summands.mp hz
      obtain ⟨a,ha,ha'⟩ := mem_planeRow.mp hz1
      obtain ⟨b,hb,hb'⟩ := mem_planeRow.mp hz2
      change z = a*x^2+l at ha'
      change y-z = b*(h-x)^2+r at hb'
      exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _, by change a*x^2+b*(h-x)^2 = y-l-r; linear_combination -ha' - hb'⟩,Prod.ext rfl ha'.symm⟩⟩
    have cap (ab : K × K) (hab : ab ∈ s ×ˢ s) : (points ab).card ≤ 2 := by
      apply Finset.card_image_le.trans
      obtain ⟨a,b⟩ := ab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      apply LogBoundCore.line_branch _ 0 (y-l-r-b*h^2) 1 (2*b*h) (a+b) 0
        (hs.pair_ne _ ha _ hb) (Or.inl one_ne_zero)
      intro t ht
      linear_combination -(mem_filter.mp ht).2
    change S.card ≤ 18
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ab ∈ s ×ˢ s, 2 := sum_le_sum cap
      _ ≤ 18 := by simp only [sum_const, card_product, nsmul_eq_mul]; nlinarith [hs.small, Nat.mul_self_le_mul_self hs.small]

#print axioms three_parabolas
#print axioms row_reps
end
end LogBound
