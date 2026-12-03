import ShiftCount

namespace FiniteShifts
open Finset

/-- Density dips for a finite union of weak Sidon sets. Colors are fixed on all
scales. Positive differences may repeat across colors. -/
def points (E : ℕ→Prop) [DecidablePred E] (x : ℕ) := (range (x+1)).filter E

lemma points_cut (E : ℕ→Prop) [DecidablePred E] {x X : ℕ} (h : x≤X) :
    cut (points E X) x=points E x := by
  ext a
  simp only [cut,points,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,ha⟩,hx⟩; exact ⟨by omega,ha⟩
  · rintro ⟨hx,ha⟩; exact ⟨⟨by omega,ha⟩,by omega⟩

lemma color_upper {q : ℕ} (A : Finset ℕ) (c : ℕ→Fin q) {y : ℕ} (positive : 0<y)
    (support : ∀ a∈A,a≤y) (wc : ∀ z,weak (A.filter fun x => c x=z)) :
    (A.card:ℝ)≤4*((q:ℝ)+1)*Real.sqrt y := by
  let p:=(offBox A c).card
  have sq:=box_sq (S:=A) (D:=univ) (key:=c) (fun x _ => mem_univ _)
  have box : A.card^2≤q*(p+A.card) := by simpa [p] using sq
  have sub : offBox A c⊆nearPairs A c (y+1) := by
    rintro ⟨a,b⟩ h
    obtain ⟨hp,eq,ne⟩:=mem_filter.mp h
    obtain ⟨ha,hb⟩:=mem_product.mp hp
    have := support a ha; have := support b hb
    exact mem_filter.mpr ⟨hp,eq,ne,by dsimp; omega⟩
  have cls : (A.image c).card≤q := by simpa using (card_le_univ (A.image c))
  have pairs : p≤4*q*(y+1) := (card_le_card sub).trans ((near_bound A c (y+1) wc).trans (by gcongr))
  have worth : A.card^2≤q*(4*q*(y+1)+A.card) := box.trans (by gcongr)
  have ys : y+1≤2*y := by omega
  have sq' : A.card^2≤q*(4*q*(2*y)+A.card) := worth.trans (by gcongr)
  have final : A.card^2≤(4*(q+1))^2*y := by
    by_cases big : 2*q≤A.card
    · have large := Nat.mul_le_mul_right A.card big
      have slack : 16*q^2*y≤(4*(q+1))^2*y := by gcongr; nlinarith
      nlinarith [large,sq',slack]
    · have hh : A.card≤4*(q+1) := by omega
      exact (Nat.pow_le_pow_left hh 2).trans (Nat.le_mul_of_pos_right _ positive)
  have realFinal : (A.card:ℝ)^2≤(4*((q:ℝ)+1))^2*(y:ℝ) := by exact_mod_cast final
  apply le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact realFinal

def scalePairs {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (c : ℕ→ι) (T Q j : ℕ) :=
  offBox (band A (Q^j*T) (Q^(j+1)*T)) (fun x => (c x,bin T x))

lemma scale_inside {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (c : ℕ→ι) {T Q j : ℕ}
    (tp : 0<T) : scalePairs A c T Q j⊆nearPairs A c T := by
  rintro ⟨x,y⟩ h
  obtain ⟨pair,eq,no⟩:=mem_filter.mp h
  obtain ⟨hx,hy⟩:=mem_product.mp pair
  obtain ⟨ax,xl,xu⟩:=mem_filter.mp hx
  obtain ⟨ay,yl,yu⟩:=mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ax,ay⟩,congrArg Prod.fst eq,no,
    bin_close tp (by omega) (by omega) (congrArg Prod.snd eq)⟩

lemma scale_disjoint {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (c : ℕ→ι) (T : ℕ)
    {Q i j : ℕ} (qp : 0<Q) (ij : i<j) :
    Disjoint (scalePairs A c T Q i) (scalePairs A c T Q j) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hi hj
  have l:=(mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.1
  have u:=(mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2.2
  change Q^j*T<x at l
  change x≤Q^(i+1)*T at u
  have mono : Q^(i+1)≤Q^j := Nat.pow_le_pow_right qp ij
  exact (Nat.not_lt_of_ge (u.trans (Nat.mul_le_mul_right T mono))) l

lemma scale_many {q : ℕ} (A : Finset ℕ) (c : ℕ→Fin q) {T Q j M : ℕ}
    (tp : 0<T) (kp : 0<Q)
    (square : Q^(j+1)*T≤4*M^2*(band A (Q^j*T) (Q^(j+1)*T)).card^2)
    (small : 8*M^2*q*(band A (Q^j*T) (Q^(j+1)*T)).card≤T) :
    T≤8*M^2*q*(scalePairs A c T Q j).card := by
  let S:=band A (Q^j*T) (Q^(j+1)*T)
  let k:=Q^(j+1)
  let D:=(univ : Finset (Fin q)) ×ˢ range k
  let key (x:ℕ):=(c x,bin T x)
  have maps : ∀ x∈S,key x∈D := by
    intro x hx
    obtain ⟨ha,hlo,hhi⟩:=mem_filter.mp hx
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    change (x-1)/T<k
    rw [Nat.div_lt_iff_lt_mul tp]
    change x≤k*T at hhi; omega
  let p:=(scalePairs A c T Q j).card
  have bx : S.card^2≤q*k*(p+S.card) := by simpa [D,key,p,scalePairs,S,k] using box_sq maps
  have positive : 0<k := pow_pos kp _
  change k*T≤4*M^2*S.card^2 at square
  change 8*M^2*q*S.card≤T at small
  change T≤8*M^2*q*p
  have z : T≤4*M^2*q*(p+S.card) := by
    apply Nat.le_of_mul_le_mul_left (c:=k) _ positive
    nlinarith [Nat.mul_le_mul_left (4*M^2) bx]
  nlinarith


set_option maxHeartbeats 1600000 in
theorem infinitely_sparse {q : ℕ} (E : ℕ→Prop) [DecidablePred E] (c : ℕ→Fin q)
    (wc : ∀ X z,weak ((points E X).filter fun x => c x=z))
    (M L : ℕ) (mp : 0<M) : ∃ x,L≤x ∧ (M*(points E x).card)^2<x := by
  by_contra! high
  let R:=8*M*(q+1)
  let Q:=R^2
  let J:=32*M^2*q^2+1
  let D:=32*M^2*q*(q+1)
  let H:=max (L+1) (D^2)
  let T:=H*Q^J
  let X:=Q^J*T
  let A:=points E X
  have qp : 0<q := by have := (c 0).isLt; omega
  have rp : 0<R := by dsimp [R]; positivity
  have Qpos : 0<Q := pow_pos rp _
  have hp : 0<H := by dsimp [H]; omega
  have tp : 0<T := Nat.mul_pos hp (pow_pos Qpos _)
  have ht : H≤T := Nat.le_mul_of_pos_right _ (pow_pos Qpos _)
  have ltT : L<T := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)) ht
  have rootL (z : ℕ) (lo : L≤z) (hi : z≤X) :
      Real.sqrt z≤(M:ℝ)*((cut A z).card:ℝ) := by
    rw [show cut A z=points E z from points_cut E hi]
    have hs : (z:ℝ)≤((M:ℝ)*(points E z).card)^2 := by exact_mod_cast high z lo
    apply le_of_sq_le_sq ?_ (by positivity)
    rwa [Real.sq_sqrt (by positivity)]
  have rootU (z : ℕ) (zp : 0<z) (hi : z≤X) :
      ((cut A z).card:ℝ)≤4*((q:ℝ)+1)*Real.sqrt z := by
    rw [show cut A z=points E z from points_cut E hi]
    exact color_upper (points E z) c zp (fun a ha => by have := mem_range.mp (mem_filter.mp ha).1; omega) (wc z)
  have each (j : ℕ) (hj : j∈range J) : T≤8*M^2*q*(scalePairs A c T Q j).card := by
    have jJ : j<J := mem_range.mp hj
    let k:=Q^(j+1)
    let lo:=Q^j*T
    let hi:=k*T
    let S:=band A lo hi
    have kJ : k≤Q^J := Nat.pow_le_pow_right Qpos jJ
    have lop : T≤lo := Nat.le_mul_of_pos_left _ (pow_pos Qpos _)
    have ratio : hi=R^2*lo := by dsimp [hi,k,lo,Q]; rw [pow_succ]; ring
    have lhi : lo≤hi := by rw [ratio]; exact Nat.le_mul_of_pos_left _ (pow_pos rp _)
    have endHi : hi≤X := Nat.mul_le_mul_right T kJ
    have den:=rootL hi (by omega) endHi
    have top:=rootU hi (by omega) endHi
    have bot:=rootU lo (by omega) (by omega)
    have cuts : S.card+(cut A lo).card=(cut A hi).card := band_cuts A lhi
    have cutsR : (S.card:ℝ)+((cut A lo).card:ℝ)=((cut A hi).card:ℝ) := by exact_mod_cast cuts
    have ratioR : (hi:ℝ)=(R:ℝ)^2*(lo:ℝ) := by exact_mod_cast ratio
    have sqrtR : Real.sqrt hi=8*(M:ℝ)*((q:ℝ)+1)*Real.sqrt lo := by
      rw [ratioR,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
      dsimp [R]; push_cast; ring
    have sm : Real.sqrt hi≤2*(M:ℝ)*(S.card:ℝ) := by
      have scaleBot:=mul_le_mul_of_nonneg_left bot (by positivity : (0:ℝ)≤M)
      rw [←cutsR] at den
      nlinarith only [scaleBot,den,sqrtR]
    have lg : (S.card:ℝ)≤4*((q:ℝ)+1)*Real.sqrt hi := by
      have h : (0:ℝ)≤(cut A lo).card := by positivity
      linarith
    apply scale_many A c tp Qpos
    · have h := (sq_le_sq₀ (Real.sqrt_nonneg (hi:ℝ)) (by positivity : (0:ℝ)≤2*M*S.card)).mpr sm
      rw [Real.sq_sqrt (by positivity)] at h
      have h' : (hi:ℝ)≤4*(M:ℝ)^2*(S.card:ℝ)^2  := by nlinarith only [h]
      exact_mod_cast h'
    · have size : D^2*k≤T := Nat.mul_le_mul (le_max_right ..) kJ
      have sizeR : (D:ℝ)^2*(k:ℝ)≤T := by exact_mod_cast size
      have big : (D:ℝ)*Real.sqrt hi≤T := by
        apply le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        have scale:=mul_le_mul_of_nonneg_right sizeR (by positivity : (0:ℝ)≤T)
        dsimp [hi]; push_cast; nlinarith only [scale]
      dsimp [D] at big; push_cast at big
      have used:=mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ)≤8*(M:ℝ)^2*q)
      have m : 8*(M:ℝ)^2*(q:ℝ)*(S.card:ℝ)≤T := by nlinarith only [used,big]
      exact_mod_cast m
  have dis : ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint (scalePairs A c T Q) := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact scale_disjoint A c T Qpos h
    · exact (scale_disjoint A c T Qpos h).symm
  have sub : (range J).biUnion (scalePairs A c T Q)⊆nearPairs A c T := by
    intro p hp
    obtain ⟨j,_,h⟩:=mem_biUnion.mp hp
    exact scale_inside A c tp h
  have cls : (A.image c).card≤q := by simpa using (card_le_univ (A.image c))
  have total : ((range J).biUnion (scalePairs A c T Q)).card≤4*q*T :=
    (card_le_card sub).trans ((near_bound A c T (wc X)).trans (by gcongr))
  rw [card_biUnion dis] at total
  let count:=∑ j∈range J,(scalePairs A c T Q j).card
  have lower : J*T≤8*M^2*q*count := by simpa [count,Finset.mul_sum] using sum_le_sum each
  have upper:=Nat.mul_le_mul_left (8*M^2*q) total
  change 8*M^2*q*count≤8*M^2*q*(4*q*T) at upper
  have absurd:=lower.trans upper
  dsimp [J] at absurd
  nlinarith


lemma weak_subset {S T : Finset ℕ} (sub : S⊆T) (w : weak T) : weak S := by
  intro x hx y hy u hu v hv xy uv eq
  exact w _ (sub hx) _ (sub hy) _ (sub hu) _ (sub hv) xy uv eq

lemma weak_shift {S : Finset ℕ} (w : weak S) (t : ℕ) : weak (S.image (·+t)) := by
  intro x hx y hy u hu v hv xy uv eq
  obtain ⟨x₀,h₁,rfl⟩:=mem_image.mp hx
  obtain ⟨y₀,h₂,rfl⟩:=mem_image.mp hy
  obtain ⟨u₀,h₃,rfl⟩:=mem_image.mp hu
  obtain ⟨v₀,h₄,rfl⟩:=mem_image.mp hv
  have h:=w x₀ h₁ y₀ h₂ u₀ h₃ v₀ h₄ (by omega) (by omega) (by omega)
  omega

noncomputable def setPoints (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  @points (fun z => z∈A) (Classical.decPred _) x

lemma in_points {A : Set ℕ} {a x : ℕ} : a∈setPoints A x ↔ a<x+1 ∧ a∈A := by
  simp [setPoints,points]

open Classical in
theorem sparse_cover {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : Set ℕ) (S : ι→Set ℕ) (cover : ∀ x∈E,∃ i,x∈S i)
    (weakS : ∀ i X,weak (setPoints (S i) X)) (M L : ℕ) (pos : 0<M) :
    ∃ x,L≤x ∧ (M*(setPoints (E) x).card)^2<x := by
  classical
  let color (x:ℕ) : ι := if h : x∈E then Classical.choose (cover x h) else Classical.choice inferInstance
  have own (x:ℕ) (h:x∈E) : x∈S (color x) := by
    simpa [color,h] using Classical.choose_spec (cover x h)
  let e:=Fintype.equivFin ι
  apply infinitely_sparse (·∈E) (fun x => e (color x)) _ M L pos
  intro X z
  apply weak_subset _ (weakS (e.symm z) X)
  intro x hx
  obtain ⟨hx,hz⟩:=mem_filter.mp hx
  obtain ⟨hX,hE⟩:=mem_filter.mp hx
  have eq : color x=e.symm z := e.eq_symm_apply.mpr hz
  exact mem_filter.mpr ⟨hX,eq ▸ own x hE⟩

def closePoints (A : Set ℕ) (H : ℕ) : Set ℕ :=
  {x | ∃ s t,0<t ∧ t≤H ∧ s∈A ∧ s+t∈A ∧ (x=s ∨ x=s+t)}

abbrev BoxIndex (H : ℕ) := Fin (H+1) × Fin 2 × Bool

def nearBox (A : Set ℕ) {H : ℕ} (i : BoxIndex H) : Set ℕ :=
  {x | ∃ s, 0 < (i.1 : ℕ) ∧ s∈A ∧ s+(i.1 : ℕ)∈A ∧ s/(i.1 : ℕ)%2=(i.2.1 : ℕ) ∧
      x=if i.2.2 then s+(i.1 : ℕ) else s}

lemma in_nearBox {A : Set ℕ} {H x : ℕ} (hx : x∈closePoints A H) :
    ∃ i : BoxIndex H,x∈nearBox A i := by
  obtain ⟨s,t,tp,th,hs,hst,h⟩:=hx
  let i : Fin (H+1):=⟨t,by omega⟩
  let k : Fin 2:=⟨s/t%2,Nat.mod_lt _ (by decide)⟩
  rcases h with h|h
  · exact ⟨(i,k,false),s,tp,hs,hst,rfl,h⟩
  · exact ⟨(i,k,true),s,tp,hs,hst,rfl,h⟩

open Classical in
def selfCap (A : Set ℕ) (g : ℕ) : Prop := ∀ n,(unordered (setPoints (A) n) n).card≤g

open Classical in
lemma selfCap_cut {A : Set ℕ} {g : ℕ} (cap : selfCap A g) (X n : ℕ) :
    (unordered (setPoints (A) X) n).card≤g := by
  classical
  apply le_trans _ (cap n)
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hp,le⟩:=mem_filter.mp h
  obtain ⟨hx,hy,eq⟩:=mem_cross.mp hp
  exact mem_filter.mpr ⟨mem_cross.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hx).2⟩,
     mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hy).2⟩,eq⟩,le⟩

open Classical in
lemma nearBox_weak {A : Set ℕ} (cap : selfCap A 3) {H : ℕ} (i : BoxIndex H) (X : ℕ) :
    weak (setPoints (nearBox A i) X) := by
  classical
  rcases i with ⟨idx,k,o⟩
  let t:=idx.val
  let F:=setPoints (A) (X+t)
  let S:=starts F t k.val
  by_cases tp : 0<t
  · have ws : weak S:=neighboring_starts tp _ (selfCap_cut cap (X+t))
    let T:=if o then S.image (·+t) else S
    have wt : weak T := by cases o <;> simp [T,ws,weak_shift ws]
    apply weak_subset _ wt
    intro x hx
    obtain ⟨hX,box⟩:=mem_filter.mp hx
    have xle : x≤X := by have := mem_range.mp hX; omega
    obtain ⟨s,_,hs,hst,parity,h⟩:=box
    change x=(if o then s+t else s) at h
    have sle : s≤X := by cases o <;> simp at h <;> omega
    have memF (a:ℕ) (ha:a∈A) (al:a≤X+t) : a∈F :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
    have memS : s∈S:=mem_filter.mpr ⟨memF s hs (by omega),memF (s+t) hst (by omega),parity⟩
    rw [h]
    cases o <;> simp [T,memS]
  · intro x hx
    obtain ⟨_,box⟩:=mem_filter.mp hx
    obtain ⟨_,h, _⟩:=box
    exact (tp h).elim

open Classical in
/-- Both colors have arbitrarily large common scales where the union of all
points with a same-color neighbor within H is smaller than sqrt(x)/M. -/
theorem common_sparse_neighbors (A B : Set ℕ) (aCap : selfCap A 3) (bCap : selfCap B 3)
    (H M L : ℕ) (mp : 0<M) : ∃ x,L≤x ∧
      (M*(setPoints (closePoints A H ∪ closePoints B H) x).card)^2<x := by
  let fam : Sum (BoxIndex H) (BoxIndex H)→Set ℕ:=Sum.elim (nearBox A) (nearBox B)
  apply sparse_cover (closePoints A H ∪ closePoints B H) fam _ _ M L mp
  · intro x hx
    rcases hx with ha|hb
    · obtain ⟨i,hi⟩:=in_nearBox ha; exact ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩:=in_nearBox hb; exact ⟨Sum.inr i,hi⟩
  · intro i X
    cases i with
    | inl l => exact nearBox_weak aCap l X
    | inr r => exact nearBox_weak bCap r X


lemma ordered_le_twice (S : Finset ℕ) (n : ℕ) :
    (cross S S n).card≤2*(unordered S n).card := by
  let U:=unordered S n
  have sub : cross S S n⊆U ∪ U.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,eq⟩:=mem_cross.mp h
    by_cases l : x≤y
    · exact mem_union_left _ (mem_filter.mpr ⟨h,l⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_cross.mpr ⟨hy,hx,by omega⟩,by dsimp; omega⟩,rfl⟩)
  have top := (card_le_card sub).trans (card_union_le ..)
  have bound : (U.image Prod.swap).card≤U.card:=card_image_le
  change (cross S S n).card≤2*U.card
  omega

open Classical in
lemma self_mass {A : Set ℕ} {g : ℕ} (cap : selfCap A g) (x : ℕ) :
    (setPoints (A) x).card^2≤2*g*(2*x+1) := by
  let S:=setPoints (A) x
  let f (p : ℕ × ℕ):=p.1+p.2
  have maps : ∀ p∈S ×ˢ S,f p∈range (2*x+1) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩:=mem_product.mp h
    have := mem_range.mp (mem_filter.mp ha).1
    have := mem_range.mp (mem_filter.mp hb).1
    apply mem_range.mpr; dsimp [f]; omega
  have l (n : ℕ) (_ : n∈range (2*x+1)) : ((S ×ˢ S).filter fun p => f p=n).card≤2*g :=
    (ordered_le_twice S n).trans (Nat.mul_le_mul_left 2 (selfCap_cut cap x n))
  simpa [S,sq] using card_le_mul_card_image_of_maps_to maps (2*g) l

open Classical in
lemma required_density {A B : Set ℕ} (aCap : selfCap A 3) (bCap : selfCap B 3) {s : ℕ}
    (cover : ∀ n,s≤n → ∃ a∈A,∃ b∈B,a+b=n) {x : ℕ} (big : 2*(s+1)≤x) :
    x≤(9*(setPoints (A) x).card)^2 ∧ x≤(9*(setPoints (B) x).card)^2 := by
  let U:=setPoints (A) x
  let V:=setPoints (B) x
  have covered (n : ℕ) (sn : s≤n) (nx : n≤x) : ∃ a∈U,∃ b∈V,a+b=n := by
    obtain ⟨a,ha,b,hb,eq⟩:=cover n sn
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,b,
           mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩,eq⟩
  have cu : cut U x=U := @points_cut (fun a=>a∈A) (Classical.decPred _) x x le_rfl
  have cv : cut V x=V := @points_cut (fun a=>a∈B) (Classical.decPred _) x x le_rfl
  have low:=product_lower covered
  rw [cu,cv] at low
  have need : x≤2*(U.card*V.card) := by omega
  have den {m n : ℕ} (cover' : x≤2*(m*n)) (small : n^2≤2*3*(2*x+1)) :
      x≤(9*m)^2 := by
    have sx : n^2≤18*x := by omega
    have hh:=Nat.pow_le_pow_left cover' 2
    have sq : x*x≤(9*m)^2*x := by
      nlinarith only [hh,Nat.mul_le_mul_left (4*m^2) sx,
        Nat.mul_le_mul_right x (show 72*m^2≤(9*m)^2 by nlinarith)]
    exact Nat.le_of_mul_le_mul_right sq (a:=x) (by omega)
  have rev : x≤2*(V.card*U.card) := by rwa [Nat.mul_comm V.card U.card]
  exact ⟨den (m:=U.card) (n:=V.card) need (self_mass bCap x),
    den (m:=V.card) (n:=U.card) rev (self_mass aCap x)⟩

open Classical in
/-- A cofinite mixed sumset with both unordered self caps at most three
needs at least sqrt(x)/18 isolated points in each color, at common scales. -/
theorem many_isolated {A B : Set ℕ} (aCap : selfCap A 3) (bCap : selfCap B 3) {s : ℕ}
    (cover : ∀ n,s≤n → ∃ a∈A,∃ b∈B,a+b=n) (H L : ℕ) :
    ∃ x,L≤x ∧ x≤(18*(setPoints (A \ closePoints A H) x).card)^2 ∧
               x≤(18*(setPoints (B \ closePoints B H) x).card)^2 := by
  classical
  let E:=closePoints A H ∪ closePoints B H
  obtain ⟨x,hx,small⟩:=common_sparse_neighbors A B aCap bCap H 18 (max L (2*(s+1))) (by decide)
  have large := required_density aCap bCap cover (x:=x) ((le_max_right ..).trans hx)
  let low:=setPoints (E) x
  change (18*low.card)^2<x at small
  have count (S : Set ℕ) (sub : closePoints S H⊆E) (z : x≤(9*(setPoints (S) x).card)^2) :
      x≤(18*(setPoints (S \ closePoints S H) x).card)^2 := by
    let U:=setPoints (S) x
    let I:=setPoints (S \ closePoints S H) x
    have subset : U⊆I∪low := by
      intro a ha
      obtain ⟨hx,hs⟩:=in_points.mp ha
      by_cases near : a∈closePoints S H
      · exact mem_union_right _ (in_points.mpr ⟨hx,sub near⟩)
      · exact mem_union_left _ (in_points.mpr ⟨hx,hs,near⟩)
    have total:= (card_le_card subset).trans (card_union_le ..)
    have lt : 18*low.card<9*U.card := by
      by_contra! h
      have q:=Nat.pow_le_pow_left h 2
      change x≤(9*U.card)^2 at z
      omega
    have needed : 9*U.card≤18*I.card := by omega
    exact z.trans (Nat.pow_le_pow_left needed 2)
  exact ⟨x,(le_max_left ..).trans hx,count A Set.subset_union_left large.1,
    count B Set.subset_union_right large.2⟩

#print axioms infinitely_sparse
#print axioms common_sparse_neighbors
#print axioms many_isolated
end FiniteShifts
