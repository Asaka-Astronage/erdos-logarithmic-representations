import Parabolas

/-! A relative displacement of two of the three branches, and the exact
old/new incidence identity. Designed for the Mac Theorem L project,
LogBoundCore / Counting / Parabolas. The functions reps and line_branch
are from that project. This is only a statement about a single plane. -/
namespace MixedPlane
open Finset LogBound
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev Branch (K : Type*) := K × (K × K)
def evalBr (a : Branch K) (x : K) : K :=
  a.1*(x-a.2.1)^2+a.2.2
def row (s : Finset (Branch K)) (l : K) : Finset (K × K) :=
  univ.filter (fun z ↦ ∃ a ∈ s, z.2 = evalBr a z.1+l)
@[simp] lemma mem_row {s : Finset (Branch K)} {l : K} {z : K × K} :
    z ∈ row s l ↔ ∃ a ∈ s, z.2 = evalBr a z.1+l := by simp [row]

theorem row_cap (s : Finset (Branch K)) (l r : K) (v : K × K)
    (size : s.card ≤ 3) (np : ∀ a ∈ s, ∀ b ∈ s, a.1 + b.1 ≠ 0) :
    reps (row s l) (row s r) v ≤ 18 := by
  obtain ⟨h,y⟩ := v
  let roots (a b : Branch K) :=
    univ.filter (fun x : K ↦ evalBr a x+evalBr b (h-x) = y-l-r)
  let first (pair : Branch K × Branch K) :=
    (roots pair.1 pair.2).image (fun x ↦ (x, evalBr pair.1 x+l))
  have cap (ab : Branch K × Branch K) (hab : ab ∈ s ×ˢ s) :
      (first ab).card ≤ 2 := by
    apply Finset.card_image_le.trans
    obtain ⟨a,b⟩ := ab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    apply LogBoundCore.line_branch _ 0
      (y-l-r-a.2.2-b.2.2-a.1*a.2.1^2-b.1*(h-b.2.1)^2)
      1 (2*a.1*a.2.1+2*b.1*(h-b.2.1)) (a.1+b.1) 0
      (np _ ha _ hb) (Or.inl one_ne_zero)
    intro t ht
    have e : evalBr a t+evalBr b (h-t) = y-l-r := (mem_filter.mp ht).2
    unfold evalBr at e
    linear_combination -e
  have cover : summands (row s l) (row s r) (h,y) ⊆ (s ×ˢ s).biUnion first := by
    rintro ⟨x,z⟩ hx
    obtain ⟨hu,hv⟩ := mem_summands.mp hx
    obtain ⟨a,ha,ea⟩ := mem_row.mp hu
    obtain ⟨b,hb,eb⟩ := mem_row.mp hv
    change z = evalBr a x+l at ea
    change y-z = evalBr b (h-x)+r at eb
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩, ?_⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,
      by change evalBr a x+evalBr b (h-x)=y-l-r;linear_combination -ea-eb⟩,Prod.ext rfl ea.symm⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ab ∈ s ×ˢ s, 2 := sum_le_sum cap
    _ ≤ 18 := by simp only [sum_const, card_product, nsmul_eq_mul];nlinarith [Nat.mul_self_le_mul_self size]

def relative (w : K) (v : K × K) : Finset (Branch K) :=
  {(1,v), (w,-v), (2*w/(1+w),0)}

lemma sq_or_scaled (w : K) (nw : ¬ IsSquare w) (x : K) :
    (∃ t : K, x=t^2) ∨ (∃ t : K, x=w*t^2) := by
  by_cases hx : IsSquare x
  · obtain ⟨t,ht⟩ := hx
    exact Or.inl ⟨t, by simpa [pow_two] using ht⟩
  have w0 : w ≠ 0 := fun h ↦ nw (h ▸ IsSquare.zero)
  have x0 : x ≠ 0 := fun h ↦ hx (h ▸ IsSquare.zero)
  have hq : quadraticChar K (x/w) = 1 := by
    have e := congrArg (quadraticChar K) (div_mul_cancel₀ x w0)
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr nw,
      quadraticChar_neg_one_iff_not_isSquare.mpr hx] at e
    linarith
  obtain ⟨t,ht⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero x0 w0)).mp hq
  exact Or.inr ⟨t,by rw [div_eq_iff w0] at ht;rw [ht];ring⟩

theorem displaced_cover (w : K) (v : K × K) (l r : K) (z : K × K)
    (h2 : (2:K) ≠ 0) (nw : ¬ IsSquare w) (den : 1+w ≠ 0) :
    1 ≤ reps (row (relative w v) l) (row (relative w v) r) z := by
  obtain ⟨h,y⟩ := z
  have aux (a b : Branch K) (ha : a ∈ relative w v) (hb : b ∈ relative w v)
      (x : K) (eq : evalBr a x+evalBr b (h-x)=y-l-r) :
      1 ≤ reps (row (relative w v) l) (row (relative w v) r) (h,y) := by
    apply card_pos.mpr
    refine ⟨(x,evalBr a x+l),mem_summands.mpr
      ⟨mem_row.mpr ⟨a,ha,rfl⟩,mem_row.mpr ⟨b,hb,?_⟩⟩⟩
    change y-(evalBr a x+l)=evalBr b (h-x)+r
    linear_combination -eq
  rcases sq_or_scaled w nw ((y-l-r-w*h^2/(1+w))/(1+w)) with ⟨t,ht⟩|⟨t,ht⟩
  · apply aux (1,v) (w,-v) (by simp [relative]) (by simp [relative]) (v.1+w*h/(1+w)+t)
    rw [div_eq_iff den] at ht
    simp only [evalBr,Prod.fst_neg,Prod.snd_neg]
    rw [show y-l-r=w*h^2/(1+w)+t^2*(1+w) by linear_combination ht]
    field_simp
    ring
  · let b : Branch K := (2*w/(1+w),0)
    have hb : b ∈ relative w v := by simp [b,relative]
    apply aux b b hb hb (h/2+(1+w)*t/2)
    rw [div_eq_iff den] at ht
    simp only [evalBr,b,Prod.fst_zero,Prod.snd_zero]
    rw [show y-l-r=w*h^2/(1+w)+w*t^2*(1+w) by linear_combination ht]
    field_simp
    ring

theorem main_plane (w : K) (v : K × K) (l r : K) (z : K × K)
    (h2 : (2:K) ≠ 0) (nw : ¬ IsSquare w) (den : 1+w ≠ 0)
    (h3 : 3+w ≠ 0) (h4 : 1+3*w ≠ 0) :
    1 ≤ reps (row (relative w v) l) (row (relative w v) r) z ∧
    reps (row (relative w v) l) (row (relative w v) r) z ≤ 18 := by
  refine ⟨displaced_cover w v l r z h2 nw den, row_cap _ _ _ _ ?_ ?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  · have w0 : w ≠ 0 := fun h ↦ nw (h ▸ IsSquare.zero)
    have qq : 2*w/(1+w) ≠ 0 := div_ne_zero (mul_ne_zero h2 w0) den
    have a1 : 1+2*w/(1+w) ≠ 0 := by
      intro hh;field_simp at hh;apply h4;linear_combination hh
    have a2 : w+2*w/(1+w) ≠ 0 := by
      intro hh;field_simp at hh;apply mul_ne_zero w0 h3;linear_combination hh
    have dbl (a : K) (ha : a ≠ 0) : a+a ≠ 0 := by rw [← two_mul];exact mul_ne_zero h2 ha
    intro a ha b hb
    simp only [relative,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | exact dbl _ one_ne_zero | exact dbl _ w0 | exact dbl _ qq |
        exact a1 | exact a2 | exact den | rw [add_comm];exact a1 |
        rw [add_comm];exact a2 | rw [add_comm];exact den

/-- The number of representations by one shifted branch is exactly
the number of old points on one line after the quadratic shear. -/
theorem incidence (d : Finset (K × K)) (a u b h k : K) :
    reps d (row {(a,u,b)} 0) (h,k) =
      (d.filter fun z ↦ z.2+a*z.1^2=2*a*(h-u)*z.1+(k-b-a*(h-u)^2)).card := by
  unfold reps summands
  congr 1
  ext z
  simp only [mem_filter,mem_row,mem_singleton,exists_eq_left,evalBr,
    Prod.fst_sub,Prod.snd_sub,add_zero]
  exact and_congr_right fun _ ↦ ⟨fun e ↦ by linear_combination -e,
    fun e ↦ by linear_combination -e⟩


/-- For any prime used by Theorem L one single nonsquare works
simultaneously for every relative vector, vertical shift and target.
The small exceptional set is the one in LogBound.three_parabolas. -/
theorem prime_menu (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ w : ZMod p, ∀ (v : ZMod p × ZMod p) (l r : ZMod p) (z : ZMod p × ZMod p),
      1 ≤ reps (row (relative w v) l) (row (relative w v) r) z ∧
      reps (row (relative w v) l) (row (relative w v) r) z ≤ 18 := by
  let F := ZMod p
  have nz (n : ℕ) (hn : 0 < n) (small : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt small,hn.ne'] at hv
  have t2 : (2 : F) ≠ 0 := nz 2 (by decide) (by omega)
  have t3 : (3 : F) ≠ 0 := nz 3 (by decide) (by omega)
  have nonbinary : ringChar F ≠ 2 := by change ringChar (ZMod p) ≠ 2;rw [ZMod.ringChar_zmod_n];omega
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := F) nonbinary
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  let bad : Finset F := {0, -1, -3, -1/3}
  have nb : bad.card ≤ 4 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have ex : ∃ x : F, a*x^2 ∉ bad := by
    by_contra! he
    have bound := card_le_of_fibers (univ : Finset F) bad (fun t ↦ a*t^2) 2
      (fun t _ ↦ he t) (fun z _ ↦ by
        apply LogBoundCore.line_branch _ 0 z 1 0 a 0 a0 (Or.inl one_ne_zero)
        intro t ht
        simpa using (mem_filter.mp ht).2.symm)
    rw [card_univ,show Fintype.card F = p from ZMod.card p] at bound
    omega
  obtain ⟨x,hx⟩ := ex
  let w := a*x^2
  have nw : w ∉ bad := hx
  simp only [bad,mem_insert,mem_singleton,not_or] at nw
  obtain ⟨hw,no1,no3,noinv⟩ := nw
  have nsw : ¬ IsSquare w := by
    have x0 : x ≠ 0 := fun h ↦ hw (by simp [w,h])
    have chr : quadraticChar F w = -1 := by
      simp [w,map_mul,quadraticChar_sq_one' x0,quadraticChar_neg_one_iff_not_isSquare.mpr ha]
    exact quadraticChar_neg_one_iff_not_isSquare.mp chr
  have winv : 1+3*w ≠ 0 := by
    intro h
    apply noinv
    rw [eq_div_iff t3]
    linear_combination h
  exact ⟨w,fun v l r z ↦ main_plane w v l r z t2 nsw (by intro h;apply no1;linear_combination h)
    (by intro h;apply no3;linear_combination h) winv⟩

#print axioms prime_menu

#print axioms main_plane
#print axioms incidence
end
end MixedPlane
