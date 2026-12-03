import Rank

namespace FiniteET

open Finset

def CompleteTile (D : ℕ) (P Q : Finset ℕ) : Prop :=
  P.card*Q.card=D ∧ ∀ n < D,∃ x∈P,∃ y∈Q,x+y=n

def IsExtremalForm (A B : Finset ℕ) (g h : ℕ) : Prop :=
  ∃ P Q : Finset ℕ, P.card=g ∧ Q.card=h ∧ CompleteTile (g*h) P Q ∧
    A=pack (g*h) P highA ∧ B=pack (g*h) Q highB

theorem exact_properties {D : ℕ} {P Q : Finset ℕ} (tile : CompleteTile D P Q) :
    UniqueCross P Q ∧ ∀ x∈P,∀ y∈Q,x+y < D := by
  let sums:=(P ×ˢ Q).image fun p => p.1+p.2
  have sub : range D⊆sums := by
    intro n hn
    obtain ⟨x,hx,y,hy,e⟩ := tile.2 n (mem_range.mp hn)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,e⟩
  have lim : (P ×ˢ Q).card=D := (card_product P Q).trans tile.1
  have full : range D=sums := eq_of_subset_of_card_le sub (by
    rw [card_range,←lim]; exact card_image_le)
  have inj : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) (↑(P ×ˢ Q) : Set (ℕ×ℕ)) := by
    apply card_image_iff.mp
    change sums.card=(P ×ˢ Q).card
    rw [←full,card_range,lim]
  constructor
  · intro x hx y hy z hz w hw eq
    have h: (x,y)=(z,w) := inj (mem_product.mpr ⟨hx,hy⟩) (mem_product.mpr ⟨hz,hw⟩) eq
    exact Prod.mk.inj h
  · intro x hx y hy
    apply mem_range.mp
    rw [full]
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

/-- A fixed right factor has at most one finite left complement for a given
complete interval. This also replaces mask-polynomial cancellation. -/
theorem cancel_low {D : ℕ} {X X' Y : Finset ℕ} (y0 : 0∈Y)
    (t : CompleteTile D X Y) (t' : CompleteTile D X' Y) : X=X' := by
  have H:=exact_properties t
  have G:=exact_properties t'
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have direction (U V : Finset ℕ) (uniq : UniqueCross U Y)
        (bound : ∀ x∈U,∀ y∈Y,x+y < D) (other : CompleteTile D V Y)
        (prior : ∀ x < n,x∈V → x∈U) (hn : n∈U) : n∈V := by
      have lt : n < D := by simpa using bound n hn 0 y0
      obtain ⟨x,hx,y,hy,e⟩ := other.2 n lt
      by_cases zero : y=0
      · have same : x=n := by omega
        exact same ▸ hx
      have h:= (uniq x (prior x (by omega) hx) y hy n hn 0 y0 (by omega)).2
      contradiction
    exact ⟨direction X X' H.1 H.2 t' (fun x hx => (ih x hx).mpr),
      direction X' X G.1 G.2 t (fun x hx => (ih x hx).mp)⟩

theorem extend_low {D : ℕ} {P Q : Finset ℕ} (pos : 0 < D) (q0 : 0∈Q)
    (tile : CompleteTile D P Q) : CompleteTile (2*D) (pack D P (range 2)) Q := by
  have low (p) (hp : p∈P) : p < D := by simpa using (exact_properties tile).2 p hp 0 q0
  constructor
  · rw [card_pack pos low,card_range,Nat.mul_assoc,tile.1]
  · intro n hn
    obtain ⟨x,hx,y,hy,h⟩ := tile.2 (n%D) (Nat.mod_lt _ pos)
    have hi : n/D < 2 := (Nat.div_lt_iff_lt_mul pos).mpr hn
    refine ⟨D*(n/D)+x,mem_pack.mpr ⟨_,mem_range.mpr hi,x,hx,rfl⟩,y,hy,?_⟩
    have hh:=Nat.mod_add_div n D
    omega

/-- The numeric equality conditions when the preceding digit has opposite
color. z counts the retained low points; b' is the size before that digit. -/
theorem equality_numbers {a b b' k l z r g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (a0 : 0 < a) (k0 : 0 < k) (l2 : 2 ≤ l) (bsize : b=l*b')
    (ka : k*a ≤ 2*g) (bc : b ≤ 2*h) (tail : 2*z+(k-1)*a ≤ 2*g)
    (incomplete : r ≤ z*b') (eq : k*(a*b)+r=5*g*h) :
    k=1 ∧ a=2*g ∧ b=2*h ∧ z=g ∧ b'=h ∧ l=2 ∧ r=g*h := by
  have bz : 2*b' ≤ b := bsize ▸ Nat.mul_le_mul_right _ l2
  have bsmall : b' ≤ h := by omega
  have zsmall : z ≤ g := by omega
  have rsmall : r ≤ g*h := incomplete.trans (Nat.mul_le_mul zsmall bsmall)
  have top : (k*a)*b=4*g*h := by
    have maxprod:=Nat.mul_le_mul ka bc
    nlinarith
  have rfull : r=g*h := by nlinarith
  have kfull : k*a=2*g := by
    by_contra! hne
    have hlt : k*a < 2*g := by omega
    have H:=Nat.mul_lt_mul_of_pos_right hlt (show 0 < 2*h by omega)
    have E:=Nat.mul_le_mul_left (k*a) bc
    nlinarith
  have bfull : b=2*h := by
    by_contra! hne
    have H:=Nat.mul_lt_mul_of_pos_left (show b < 2*h by omega) (show 0 < 2*g by omega)
    rw [kfull] at top
    nlinarith
  have zfull : z=g := by
    by_contra! hne
    have H:=Nat.mul_lt_mul_of_pos_right (show z < g by omega) hh
    have E:=Nat.mul_le_mul_left z bsmall
    omega
  have b'full : b'=h := by
    by_contra! hne
    have H:=Nat.mul_lt_mul_of_pos_left (show b' < h by omega) hg
    rw [zfull] at incomplete
    omega
  have k1 : k=1 := by
    rw [zfull] at tail
    have v : (k-1)*a=0 := by omega
    rcases Nat.mul_eq_zero.mp v with h|h <;> omega
  have lfull : l=2 := by
    apply Nat.mul_right_cancel hh
    rw [←b'full,←bsize,b'full,bfull]
  rw [k1,Nat.one_mul] at kfull
  exact ⟨k1,kfull,bfull,zfull,b'full,lfull,rfull⟩

theorem high_forms {D : ℕ} (P Q : Finset ℕ) :
    pack D P (range 2) ∪ P.image (4*D+·)=pack D P highA ∧
    pack (2*D) Q (range 2)=pack D Q highB := by
  have two : range 2=({0,1}:Finset ℕ) := by decide
  constructor
  · ext n
    simp only [mem_union,mem_image,mem_pack,highA,two,mem_insert,mem_singleton,
      exists_eq_or_imp,exists_eq_left,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    simp [Nat.mul_comm,or_assoc]
  · ext n
    simp only [mem_pack,highB,two,mem_insert,mem_singleton,exists_eq_or_imp,
      exists_eq_left,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    simp [Nat.mul_comm]

def periodicPrefix (L m : ℕ) (X : Finset ℕ) := (range L).filter fun z => z%m∈X

theorem periodic_cut {L m q : ℕ} {X : Finset ℕ} (hm : 0 < m) (low : ∀ x∈X,x < m)
    (limit : L ≤ m*q) :
    (pack m X (range q)).filter (· < L)=periodicPrefix L m X := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr hl,(decode hm low hz).2⟩
  · intro h
    obtain ⟨hz,hr⟩ := mem_filter.mp h
    have hl:=mem_range.mp hz
    exact mem_filter.mpr ⟨mem_from_remainder hm (hl.trans_le limit) hr,hl⟩

theorem periodic_trunc {L m : ℕ} {X : Finset ℕ} (hm : 0 < m) (low : ∀ x∈X,x < m) :
    periodicPrefix L m X=truncPack m (L/m) (L%m) X := by
  have limit : L ≤ m*L := by simpa using Nat.mul_le_mul_right L hm
  exact (periodic_cut hm low limit).symm.trans (clipped_pack hm low limit)

theorem periodic_shrink {L p l : ℕ} {X : Finset ℕ} (hp : 0 < p) (hl : 0 < l)
    (low : ∀ x∈X,x < p) :
    periodicPrefix L (p*l) (pack p X (range l))=periodicPrefix L p X := by
  ext z
  have modmod : z%(p*l)%p=z%p := Nat.mod_mod_of_dvd _ (dvd_mul_right p l)
  constructor
  · intro h
    obtain ⟨hz,hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hz,modmod ▸ (decode hp low hr).2⟩
  · intro h
    obtain ⟨hz,hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hz,mem_from_remainder hp (Nat.mod_lt _ (Nat.mul_pos hp hl)) (modmod ▸ hr)⟩

theorem opposite_equality {g h L p l : ℕ} {X Y A : Finset ℕ} (hg : 0 < g) (hh : 0 < h)
    (tile : LowTile p X Y) (hl : 2 ≤ l) (active : p*l < L)
    (shape : A=periodicPrefix L (p*l) X)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs (pack p Y (range l)) n).card ≤ h)
    (eq : L=5*g*h) : IsExtremalForm A (pack p Y (range l)) g h := by
  let m:=p*l
  let k:=L/m
  let r:=L%m
  let Z:=X.filter (· < r)
  let B:=pack p Y (range l)
  let D:=g*h
  have Dpos : 0 < D := Nat.mul_pos hg hh
  have lp : 0 < l := by omega
  have full : LowTile m X B := (tile.swap.grow lp).swap
  have mp:=full.pos
  have dec : r+m*k=L := Nat.mod_add_div L m
  have rm : r < m := Nat.mod_lt _ mp
  have kp : 0 < k := Nat.div_pos active.le mp
  have periodic : ∀ z < L,z%m∈X → z∈A := by
    intro z hz hr
    rw [shape]
    exact mem_filter.mpr ⟨mem_range.mpr hz,hr⟩
  obtain ⟨ka,remain,bc⟩ := prefix_budgets full active periodic (Finset.Subset.refl B) ca cb
  change k*X.card ≤ 2*g at ka
  change 2*Z.card+(k-1)*X.card ≤ 2*g at remain
  obtain ⟨_,_,_,_,_,x0,y0⟩ := tile_geometry tile
  obtain ⟨u,hu,xc⟩ := tile.centerX
  obtain ⟨v,hv,yc⟩ := tile.centerY
  have xp (x) (hx : x∈X) : x < p := (xc x hx).1.trans_lt hu
  have yp (y) (hy : y∈Y) : y < p := (yc y hy).1.trans_lt hv
  have Bsize : B.card=l*Y.card := by dsimp [B]; rw [card_pack tile.pos yp,card_range]
  have rlow : r < p := by
    by_contra! rhs
    have zX : Z=X := filter_true_of_mem fun x hx => (xp x hx).trans_le rhs
    rw [zX] at remain
    have expandCount : (k-1)*X.card+X.card=k*X.card := by
      conv_rhs => rw [show k=(k-1)+1 by omega,Nat.add_mul,one_mul]
    have budget : k*X.card+X.card ≤ 2*g := by omega
    have M:=Nat.mul_le_mul budget bc
    have prod:=full.size
    have lower : m*k+m ≤ 4*g*h := by rw [←prod]; nlinarith only [M]
    dsimp [D] at Dpos
    nlinarith
  have num:=equality_numbers hg hh (card_pos.mpr ⟨0,x0⟩) kp hl Bsize
    ka bc remain (tail_count tile rlow.le) (show k*(X.card*B.card)+r=5*g*h by rw [full.size]; nlinarith)
  obtain ⟨k1,cX,_,cZ,cY,l2,rD⟩ := num
  have pD : p=2*D := by rw [←tile.size,cX,cY]; dsimp [D]; ring
  have mD : m=4*D := by dsimp [m]; rw [pD,l2]; ring
  have tZ : CompleteTile D Z Y := by
    refine ⟨by rw [cZ,cY],?_⟩
    intro n hn
    obtain ⟨x,hx,y,hy,e⟩ := tile.cover n (by omega)
    exact ⟨x,mem_filter.mpr ⟨hx,by dsimp [D] at hn; omega⟩,y,hy,e⟩
  have tX : CompleteTile (2*D) X Y := pD ▸ And.intro tile.size tile.cover
  have sameX := cancel_low y0 tX (extend_low Dpos y0 tZ)
  have ample : ∀ x∈X,x < m := by
    intro x hx
    have pp : p ≤ p*l := by simpa using Nat.mul_le_mul_left p lp
    exact (xp x hx).trans_le pp
  have form : A=pack m X (range k) ∪ Z.image (m*k+·) := shape.trans (periodic_trunc mp ample)
  rw [k1,Nat.mul_one] at form
  have rangeOne : range 1=({0}:Finset ℕ) := by decide
  rw [rangeOne,pack_zero_high,sameX,mD] at form
  refine ⟨Z,Y,cZ,cY,tZ,form.trans (high_forms Z Y).1,?_⟩
  rw [pD,l2]
  exact (high_forms Z Y).2

theorem active_form {L g h : ℕ} {A B : Finset ℕ} (ds : Digits) (c : Bool)
    (hg : 0 < g) (hh : 0 < h) (rad : ∀ p∈ds,2 ≤ p.1) (active : span ds < L)
    (aForm : A=periodicPrefix L (span ds) (block ds c)) (bForm : B=block ds (!c))
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h)
    (eq : L=5*g*h) : IsExtremalForm A B g h := by
  induction ds using List.reverseRecOn with
  | nil =>
    have tile := tile_of_digits ([] : Digits) rad c
    have res : ∀ z < L,z%span []∈block [] c → z∈A := by
      intro z hz h
      rw [aForm]
      exact mem_filter.mpr ⟨mem_range.mpr hz,h⟩
    have sub : block [] (!c)⊆B := bForm ▸ Finset.Subset.refl _
    have H:=(prefix_budgets tile active res sub ca cb).1
    simp [span,block] at H
    have gh : g ≤ g*h := by simpa using Nat.mul_le_mul_left g hh
    nlinarith
  | append_singleton pre pp ih =>
    obtain ⟨q,o⟩ := pp
    have rr : ∀ p∈pre,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have q2 : 2 ≤ q := rad (q,o) (by simp)
    have qp : 0 < q := by omega
    have tile := tile_of_digits pre rr c
    obtain ⟨u,hu,rc⟩:=tile.centerX
    have low (x) (hx : x∈block pre c) : x < span pre := (rc x hx).1.trans_lt hu
    rw [span_snoc] at active aForm
    rw [block_snoc] at aForm bForm
    by_cases own : o=c
    · have ne : o≠ !c := by cases c <;> simp_all
      have sa : A=periodicPrefix L (span pre) (block pre c) := by
        simpa [radixSide,own,periodic_shrink tile.pos qp low] using aForm
      have sb : B=block pre (!c) := by simpa [radixSide,ne,pack_zero_high] using bForm
      have psmall : span pre ≤ span pre*q := by simpa using Nat.mul_le_mul_left (span pre) qp
      exact ih rr (psmall.trans_lt active) sa sb
    · have yes : o= !c := by cases o <;> cases c <;> simp_all
      have sa : A=periodicPrefix L (span pre*q) (block pre c) := by
        simpa [radixSide,own,pack_zero_high] using aForm
      have sb : B=pack (span pre) (block pre (!c)) (range q) := by simpa [radixSide,yes] using bForm
      rw [sb] at cb ⊢
      exact opposite_equality hg hh tile q2 active sa ca cb eq

theorem form_snoc {L q g h : ℕ} {A B : Finset ℕ} (ds : Digits) (o : Bool)
    (hg : 0 < g) (hh : 0 < h) (rad : ∀ p∈ds,2 ≤ p.1) (active : span ds < L)
    (limit : L ≤ span ds*q)
    (left : A=(block (ds++[(q,o)]) o).filter (· < L))
    (right : B=(block (ds++[(q,o)]) (!o)).filter (· < L))
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h)
    (eq : L=5*g*h) : IsExtremalForm A B g h := by
  have tile := tile_of_digits ds rad o
  obtain ⟨u,hu,cx⟩:=tile.centerX
  obtain ⟨v,hv,cy⟩:=tile.centerY
  have ne : o≠ !o := by cases o <;> decide
  rw [block_snoc] at left right
  simp only [radixSide,ite_true] at left
  simp only [radixSide,ne,ite_false,pack_zero_high] at right
  rw [filter_true_of_mem (fun y hy => ((cy y hy).1.trans_lt hv).trans active)] at right
  exact active_form ds o hg hh rad active
    (left.trans (periodic_cut tile.pos (fun x hx => (cx x hx).1.trans_lt hu) limit)) right ca cb eq

theorem form_word {g h L : ℕ} {A B : Finset ℕ} (ds : Digits) (hg : 0 < g) (hh : 0 < h)
    (rad : ∀ p∈ds,2 ≤ p.1) (limit : L ≤ span ds)
    (left : A=(block ds true).filter (· < L)) (right : B=(block ds false).filter (· < L))
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h)
    (eq : L=5*g*h) : IsExtremalForm A B g h ∨ IsExtremalForm B A h g := by
  induction ds using List.reverseRecOn with
  | nil =>
    change L ≤ 1 at limit
    have := Nat.mul_pos hg hh
    exfalso; nlinarith
  | append_singleton ds pp ih =>
    obtain ⟨q,o⟩ := pp
    have rr : ∀ p∈ds,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have q2 : 2 ≤ q := rad (q,o) (by simp)
    have qp : 0 < q := by omega
    by_cases short : L ≤ span ds
    · have cut (c : Bool) :
          (block (ds++[(q,o)]) c).filter (· < L)=(block ds c).filter (· < L) := by
        ext z
        by_cases hz : z < L
        · simp [hz,snoc_low_iff ds rr qp o c (hz.trans_le short)]
        · simp [hz]
      exact ih rr short (left.trans (cut true)) (right.trans (cut false))
    rw [span_snoc] at limit
    cases o
    · exact Or.inr (form_snoc ds false hh hg rr (by omega) limit right left cb ca (by nlinarith))
    · exact Or.inl (form_snoc ds true hg hh rr (by omega) limit left right ca cb eq)

/-- All extremal pairs, with both possibilities for the color of the top
digit. The finite support is allowed to include the first unrequired point. -/
theorem equality_classification {L g h : ℕ} (A B : Finset ℕ) (hg : 0 < g) (hh : 0 < h)
    (eq : L=5*g*h) (hu : UniqueCross A B) (hc : ∀ n < L,∃ a∈A,∃ b∈B,a+b=n)
    (sa : ∀ a∈A,a ≤ L) (sb : ∀ b∈B,b ≤ L)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) :
    IsExtremalForm A B g h ∨ IsExtremalForm B A h g := by
  have pos : 0 < L := by rw [eq]; positivity
  obtain ⟨x,hx,y,hy,he⟩ := hc 0 pos
  have xx : x=0 := by omega
  have yy : y=0 := by omega
  subst x; subst y
  have hole : ¬L∈A ∧ ¬L∈B := by
    have bad (hn : L∈A ∨ L∈B) : False := by
      have more : ∀ n < L+1,∃ x∈A,∃ y∈B,x+y=n := by
        intro n hn'
        by_cases lt : n < L
        · exact hc n lt
        rcases hn with h|h
        · exact ⟨L,h,0,hy,by omega⟩
        · exact ⟨0,hx,L,h,by omega⟩
      have upper:=sharp_upper A B hg hh hu more ca cb
      omega
    exact ⟨fun h => bad (Or.inl h),fun h => bad (Or.inr h)⟩
  obtain ⟨ds,limit,rad,rep⟩:=finite_digits L A B hx hy hu hc
  have ident (S : Finset ℕ) (c : Bool) (bound : ∀ x∈S,x ≤ L) (noLast : L∉S)
      (R : ∀ n < L,n∈S ↔ allowed ds c n) : S=(block ds c).filter (· < L) := by
    ext n
    by_cases lt : n < L
    · simp [lt,block_iff_allowed ds rad,R n lt]
    · have out : n∉S := by
        intro h
        have := bound n h
        have e : n=L := by omega
        exact noLast (e ▸ h)
      simp [lt,out]
  exact form_word ds hg hh rad limit (ident A true sa hole.1 (fun n hn => (rep n hn).1))
    (ident B false sb hole.2 (fun n hn => (rep n hn).2)) ca cb eq

/-- Every low complete interval tile in the classification really attains the
bound, including integer sums beyond the covered interval. -/
theorem every_form_works {g h : ℕ} {A B : Finset ℕ} (hg : 0 < g) (hh : 0 < h)
    (shape : IsExtremalForm A B g h) :
    (∀ x∈A,x < 5*(g*h)) ∧ (∀ y∈B,y < 5*(g*h)) ∧
    UniqueCross A B ∧ (∀ n,(selfPairs A n).card ≤ g ∧ (selfPairs B n).card ≤ h) ∧
    (∀ n < 5*(g*h), ∃ a∈A,∃ b∈B,a+b=n) := by
  obtain ⟨P,Q,pg,qh,tile,rfl,rfl⟩ := shape
  let D:=g*h
  have pos : 0 < D := Nat.mul_pos hg hh
  obtain ⟨x,hx,y,hy,eq⟩ := tile.2 0 pos
  have x0 : x=0 := by omega
  have y0 : y=0 := by omega
  subst x; subst y
  obtain ⟨uniq,lowSum⟩ := exact_properties tile
  have pl (p) (hp : p∈P) : p < D := by simpa using lowSum p hp 0 hy
  have ql (q) (hq : q∈Q) : q < D := by simpa using lowSum 0 hx q hq
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx'
    obtain ⟨a,ha,p,hp,rfl⟩ := mem_pack.mp hx'
    have := pl p hp
    change D*a+p < 5*D
    simp only [highA,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> omega
  · intro y hy'
    obtain ⟨b,hb,q,hq,rfl⟩ := mem_pack.mp hy'
    have := ql q hq
    change D*b+q < 5*D
    simp only [highB,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;> omega
  · intro x hx' y hy' z hz w hw he
    obtain ⟨a,ha,p,hp,rfl⟩ := mem_pack.mp hx'
    obtain ⟨b,hb,q,hq,rfl⟩ := mem_pack.mp hy'
    obtain ⟨c,hc,s,hs,rfl⟩ := mem_pack.mp hz
    obtain ⟨e,he',t,ht,rfl⟩ := mem_pack.mp hw
    have E : D*(a+b)+(p+q)=D*(c+e)+(s+t) := by
      simpa only [D,Nat.mul_add,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using he
    have high := congrArg (·/D) E
    simp [Nat.mul_add_div pos,Nat.div_eq_of_lt (lowSum p hp q hq),
      Nat.div_eq_of_lt (lowSum s hs t ht),D] at high
    obtain ⟨rfl,rfl⟩ := high_cross a ha b hb c hc e he' high
    obtain ⟨rfl,rfl⟩ := uniq p hp q hq s hs t ht (by omega)
    exact ⟨rfl,rfl⟩
  · intro n
    exact ⟨(pack_self_bound pos pl highA_sidon n).trans_eq pg,
      (pack_self_bound pos ql highB_sidon n).trans_eq qh⟩
  · intro n hn
    have hd : n/D < 5 := (Nat.div_lt_iff_lt_mul pos).mpr hn
    have top : ∃ a∈highA,∃ b∈highB,a+b=n/D := by
      generalize e : n/D = i at hd ⊢
      interval_cases i <;> decide
    obtain ⟨a,ha,b,hb,H⟩ := top
    obtain ⟨p,hp,q,hq,low⟩ := tile.2 (n%D) (Nat.mod_lt _ pos)
    refine ⟨D*a+p,mem_pack.mpr ⟨a,ha,p,hp,rfl⟩,D*b+q,mem_pack.mpr ⟨b,hb,q,hq,rfl⟩,?_⟩
    calc
      _ = D*(a+b)+(p+q) := by ring
      _ = n := by rw [H,low,Nat.add_comm,Nat.mod_add_div]

#print axioms equality_classification
#print axioms every_form_works

end FiniteET
