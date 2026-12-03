import Balanced

namespace FiniteET

open Finset

/-- A directed injective matching of points at distance at most d.
Pairing sorted ranks gives such maps in both directions. -/
def Directed (A B : Finset ℕ) (d : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧
    ∀ x∈A, f x∈B ∧ x ≤ f x+d ∧ f x ≤ x+d

theorem partial_width {m r u v d : ℕ} {A X Y Z : Finset ℕ}
    (measure : m=u+v+1) (tile : LowTile m X Y) (rc : centered Y v)
    (xu : ∀ x∈X,x ≤ u) (zero : 0∈Z) (trunc : ∀ x∈X,x < r → x∈Z)
    (rle : r ≤ u) (low : X⊆A) (tail : ∀ z∈Z,m+z∈A)
    (size : Y.card=X.card+Z.card) (matchXY : Directed A Y d) : m+r ≤ 4*d := by
  obtain ⟨f,inj,F⟩ := matchXY
  have zbound (z) (hz : z∈Z) : m+z ≤ v+d := by
    have h := F _ (tail z hz)
    have vbound := (rc _ h.1).1
    omega
  have h0 := zbound 0 zero
  let e:=d-(u+1)
  have de : d=u+1+e := by dsimp [e]; omega
  have zsmall (z) (hz : z∈Z) : z ≤ e := by have := zbound z hz; omega
  let E:=Y.filter (· ≤ e)
  have smallY : Z.card ≤ E.card := by
    apply card_le_card_of_injOn (fun z => v-f (m+z))
    · intro z hz
      have h := F _ (tail z hz)
      have h' := rc _ h.1
      exact mem_filter.mpr ⟨h'.2,by change v-f (m+z) ≤ e; omega⟩
    · intro z hz t ht eq
      have l := F _ (tail z hz)
      have h := F _ (tail t ht)
      have l' := (rc _ l.1).1
      have h' := (rc _ h.1).1
      change v-f (m+z)=v-f (m+t) at eq
      have e' : f (m+z)=f (m+t) := by omega
      have := inj (tail _ hz) (tail _ ht) e'
      omega
  have budget (V : Finset ℕ) (sub : V⊆Y) (cond : ∀ y∈V,u+d+y < v) : V.card ≤ Z.card := by
    let images:=X.image f
    let reflected:=V.image (v-·)
    have c₁ : images.card=X.card := card_image_of_injOn (fun x hx y hy he => inj (low hx) (low hy) he)
    have c₂ : reflected.card=V.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have lx := (rc x (sub hx)).1
      have ly := (rc y (sub hy)).1
      change v-x=v-y at he
      omega
    have ib {z} (hz : z∈images) : z∈Y ∧ z ≤ u+d := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have t := F x (low hx)
      have := xu x hx
      exact ⟨t.1,by omega⟩
    have rb {z} (hz : z∈reflected) : z∈Y ∧ u+d < z := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact ⟨(rc _ (sub hy)).2,by have := cond y hy; omega⟩
    have dis : Disjoint images reflected :=
      disjoint_left.mpr fun _ hi hr => (not_lt_of_ge (ib hi).2) (rb hr).2
    have sub' : images∪reflected⊆Y := by
      intro z hz
      rcases mem_union.mp hz with H|H
      · exact (ib H).1
      · exact (rb H).1
    have H:=card_le_card sub'
    rw [card_union_of_disjoint dis,c₁,c₂,size] at H
    omega
  have extra (w t : ℕ) (hw : w∈Y) (we : e < w) (wt : w ≤ t) : v ≤ u+d+t := by
    by_contra! H
    have wn : w∉E := fun H => (not_le_of_gt we) (mem_filter.mp H).2
    have b := budget (insert w E) (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hr
      · exact hw
      · exact (mem_filter.mp hr).1) (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hr
      · omega
      · have : y ≤ e := (mem_filter.mp hr).2
        omega)
    rw [card_insert_of_notMem wn] at b
    omega
  have msmall : m ≤ 2*d+2*u+1 := by
    by_contra! H
    obtain ⟨x,hx,y,hy,xy⟩ := tile.cover (e+u+1) (by omega)
    have := xu x hx
    have := extra y (e+u+1) hy (by omega) (by omega)
    omega
  by_cases short : r ≤ 2*e+1
  · omega
  obtain ⟨x,hx,y,hy,xy⟩ := tile.cover (2*e+1) (by omega)
  have := zsmall x (trunc x hx (by omega))
  have := extra y (2*e+1) hy (by omega) (by omega)
  omega

theorem full_width {k m d : ℕ} {A X Y : Finset ℕ} (two : 2 ≤ k)
    (tile : LowTile m X Y) (zero : 0∈X) (size : Y.card=k*X.card)
    (tail : ∀ x∈X,m*(k-1)+x∈A) (matchXY : Directed A Y d) : k*m ≤ 4*d := by
  obtain ⟨f,inj,F⟩ := matchXY
  let z:=m*(k-1)
  let t:=z-d
  let S:=Y.filter (· < t)
  let H:=Y.filter (t ≤ ·)
  obtain ⟨v,hv,rc⟩ := tile.centerY
  have f0 := F _ (tail _ zero)
  have lowF := (rc _ f0.1).1
  have tm : t ≤ m := by dsimp [t,z]; omega
  have im : X.card ≤ H.card := by
    apply card_le_card_of_injOn (fun x => f (z+x))
    · intro x hx
      have h := F _ (tail x hx)
      exact mem_filter.mpr ⟨h.1,by dsimp [t,z]; omega⟩
    · intro x hx y hy e
      have := inj (tail _ hx) (tail _ hy) e
      omega
  have dis : Disjoint S H := disjoint_left.mpr fun _ hs hh =>
    (not_le_of_gt (mem_filter.mp hs).2) (mem_filter.mp hh).2
  have sub : S∪H⊆Y := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
  have cs := card_le_card sub
  rw [card_union_of_disjoint dis] at cs
  have nlow : t ≤ X.card*S.card := by
    apply cover_count
    intro n hn
    obtain ⟨x,hx,y,hy,h⟩ := tile.cover n (hn.trans_le tm)
    exact ⟨x,hx,y,mem_filter.mpr ⟨hy,by omega⟩,h⟩
  have mass := Nat.mul_le_mul_left X.card (show S.card+X.card ≤ Y.card by omega)
  rw [Nat.mul_add,tile.size] at mass
  have zd : z ≤ d+t := by dsimp [t]; omega
  have raw : z+X.card*X.card ≤ d+m := by omega
  let l:=k-1
  have kl : k=l+1 := by dsimp [l]; omega
  have mval : m=X.card*(k*X.card) := tile.size.symm.trans (by rw [size])
  change m*l+X.card*X.card ≤ d+m at raw
  rw [mval,kl] at raw
  have square : (l*X.card)*(l*X.card) ≤ d := by nlinarith
  have dbl : k*X.card ≤ 2*(l*X.card) := by
    have h := Nat.mul_le_mul_right X.card (show k ≤ 2*l by omega)
    simpa [Nat.mul_assoc] using h
  have s₂ := Nat.mul_le_mul dbl dbl
  rw [mval]
  nlinarith

theorem tile_geometry {m : ℕ} {X Y : Finset ℕ} (tile : LowTile m X Y) :
    ∃ u v, m=u+v+1 ∧ centered X u ∧ centered Y v ∧ 0∈X ∧ 0∈Y := by
  obtain ⟨u,hu,rc⟩ := tile.centerX
  obtain ⟨v,hv,sc⟩ := tile.centerY
  obtain ⟨x,hx,y,hy,eq⟩ := tile.cover 0 tile.pos
  have xzero : x=0 := by omega
  have yzero : y=0 := by omega
  subst x; subst y
  have inU : u∈X := by simpa using (rc 0 hx).2
  have inV : v∈Y := by simpa using (sc 0 hy).2
  let sums:=(X ×ˢ Y).image fun p => p.1+p.2
  have sub : range m⊆sums := by
    intro n hn
    obtain ⟨a,ha,b,hb,e⟩ := tile.cover n (mem_range.mp hn)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩
  have full : range m=sums := by
    apply eq_of_subset_of_card_le sub
    calc
      sums.card ≤ (X ×ˢ Y).card := card_image_le
      _ = (range m).card := by rw [card_product,tile.size,card_range]
  have uv : u+v∈sums := mem_image.mpr ⟨(u,v),mem_product.mpr ⟨inU,inV⟩,rfl⟩
  rw [←full] at uv
  have upper:=mem_range.mp uv
  have pos:=tile.pos
  obtain ⟨a,ha,b,hb,e⟩ := tile.cover (m-1) (by omega)
  have := (rc a ha).1
  have := (sc b hb).1
  exact ⟨u,v,by omega,rc,sc,hx,hy⟩

def truncPack (m k r : ℕ) (X : Finset ℕ) :=
  pack m X (range k) ∪ (X.filter (· < r)).image (m*k+·)

theorem clipped_pack {L m q : ℕ} {X : Finset ℕ} (hm : 0 < m)
    (low : ∀ x∈X,x < m) (limit : L ≤ m*q) :
    (pack m X (range q)).filter (· < L)=truncPack m (L/m) (L%m) X := by
  let k:=L/m
  let r:=L%m
  have eq : r+m*k=L := Nat.mod_add_div L m
  have rm : r < m := Nat.mod_lt _ hm
  have kq : k ≤ q := Nat.le_of_mul_le_mul_left (show m*k ≤ m*q by omega) hm
  ext z
  constructor
  · intro hz
    obtain ⟨hp,hl⟩ := mem_filter.mp hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_pack.mp hp
    by_cases small : i < k
    · exact mem_union_left _ (mem_pack.mpr ⟨i,mem_range.mpr small,x,hx,rfl⟩)
    have ik : i=k := by
      by_contra h
      have b:=Nat.mul_le_mul_left m (show k+1 ≤ i by omega)
      rw [Nat.mul_succ] at b
      omega
    subst i
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩,rfl⟩)
  · intro hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_pack.mp h
      have ik : i < k := mem_range.mp hi
      have b:=Nat.mul_le_mul_left m ik
      rw [Nat.mul_succ] at b
      have xx:=low x hx
      exact mem_filter.mpr ⟨mem_pack.mpr ⟨i,mem_range.mpr (ik.trans_le kq),x,hx,rfl⟩,by omega⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      have klt : k < q := by
        by_contra! e
        have b:=Nat.mul_le_mul_left m e
        omega
      exact mem_filter.mpr ⟨mem_pack.mpr ⟨k,mem_range.mpr klt,x,hx,rfl⟩,by change m*k+x < L; omega⟩

theorem trunc_card {m k r : ℕ} {X : Finset ℕ} (hm : 0 < m) (low : ∀ x∈X,x < m) :
    (truncPack m k r X).card=k*X.card+(X.filter (· < r)).card := by
  let Z:=X.filter (· < r)
  have cardI : (Z.image (m*k+·)).card=Z.card := by
    apply card_image_of_injOn
    intro a _ b _ h
    change m*k+a=m*k+b at h
    omega
  have dis : Disjoint (pack m X (range k)) (Z.image (m*k+·)) := by
    apply disjoint_left.mpr
    intro z hz inZ
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_pack.mp hz
    obtain ⟨w,_,eq⟩ := mem_image.mp inZ
    have b:=Nat.mul_le_mul_left m (mem_range.mp hi)
    rw [Nat.mul_succ] at b
    have := low x hx
    change m*k+w=m*i+x at eq
    omega
  exact (card_union_of_disjoint dis).trans (by rw [card_pack hm low,card_range,cardI])

theorem active_width {L m d : ℕ} {A X Y : Finset ℕ} (tile : LowTile m X Y)
    (active : m < L) (shape : A=truncPack m (L/m) (L%m) X)
    (same : A.card=Y.card) (close : Directed A Y d) : L ≤ 4*d := by
  obtain ⟨u,v,measure,cx,cy,x0,_⟩ := tile_geometry tile
  have hm:=tile.pos
  have xm (x) (hx : x∈X) : x < m := (cx _ hx).1.trans_lt (by omega)
  let k:=L/m
  let r:=L%m
  let Z:=X.filter (· < r)
  have eq : r+m*k=L := Nat.mod_add_div _ _
  have rm : r < m := Nat.mod_lt _ hm
  have kp : 0 < k := Nat.div_pos active.le hm
  have size : Y.card=k*X.card+Z.card := by rw [←same,shape,trunc_card hm xm]
  have full (j) (hj : j < k) (x) (hx : x∈X) : m*j+x∈A := by
    rw [shape]
    exact mem_union_left _ (mem_pack.mpr ⟨j,mem_range.mpr hj,x,hx,rfl⟩)
  have tail (x) (hx : x∈Z) : m*k+x∈A := by
    rw [shape]
    exact mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
  by_cases noTail : r=0
  · have zz : Z=∅ := by simp [Z,noTail]
    rw [zz,card_empty,Nat.add_zero] at size
    have mk : m*k=L := by omega
    have two : 2 ≤ k := by
      by_contra! h
      have : k=1 := by omega
      simp_all
    have h:=full_width two tile x0 size (full (k-1) (by omega)) close
    rwa [Nat.mul_comm,mk] at h
  have z0 : 0∈Z := mem_filter.mpr ⟨x0,by omega⟩
  by_cases many : 2 ≤ k
  · obtain ⟨f,_,F⟩ := close
    have h := F _ (tail 0 z0)
    have b := (cy _ h.1).1
    have two := Nat.mul_le_mul_left m many
    rw [Nat.mul_comm m 2] at two
    omega
  have one : k=1 := by omega
  rw [one,Nat.one_mul] at size
  rw [one,Nat.mul_one] at eq
  have high (x) (hx : x∈Z) : m+x∈A := by simpa [one] using tail x hx
  by_cases allX : X⊆Z
  · have zX : Z=X := Finset.Subset.antisymm (filter_subset _ _) allX
    have dbl : Y.card=2*X.card := by rw [size,zX]; omega
    have h:=full_width (k:=2) (by decide) tile x0 dbl
      (fun x hx => by simpa using high x (allX hx)) close
    omega
  have rle : r ≤ u := by
    by_contra! nh
    apply allX
    intro x hx
    exact mem_filter.mpr ⟨hx,((cx _ hx).1.trans_lt nh)⟩
  have base : X⊆A := by
    intro x hx
    simpa using full 0 kp x hx
  have h:=partial_width measure tile cy (fun x hx => (cx x hx).1) z0
    (fun _ hx hr => mem_filter.mpr ⟨hx,hr⟩) rle base high size close
  omega

theorem snoc_width {L q d : ℕ} {A B : Finset ℕ} (ds : Digits) (o : Bool)
    (rad : ∀ p∈ds,2 ≤ p.1) (active : span ds < L) (limit : L ≤ span ds*q)
    (left : A=(block (ds++[(q,o)]) o).filter (· < L))
    (right : B=(block (ds++[(q,o)]) (!o)).filter (· < L))
    (same : A.card=B.card) (close : Directed A B d) : L ≤ 4*d := by
  have tile := tile_of_digits ds rad o
  obtain ⟨u,hu,cx⟩ := tile.centerX
  obtain ⟨v,hv,cy⟩ := tile.centerY
  have ne : o≠ !o := by cases o <;> decide
  rw [block_snoc] at left right
  simp only [radixSide,ite_true] at left
  simp only [radixSide,ne,ite_false,pack_zero_high] at right
  have ylow : ∀ y∈block ds (!o), y < L := fun y hy => ((cy y hy).1.trans_lt hv).trans active
  rw [filter_true_of_mem ylow] at right
  rw [right] at same close
  apply active_width tile active _ same close
  exact left.trans (clipped_pack tile.pos (fun x hx => (cx x hx).1.trans_lt hu) limit)

theorem word_width {A B : Finset ℕ} {L d : ℕ} (ds : Digits) (dpos : 0 < d)
    (rad : ∀ p∈ds,2 ≤ p.1) (limit : L ≤ span ds)
    (left : A=(block ds true).filter (· < L)) (right : B=(block ds false).filter (· < L))
    (same : A.card=B.card) (fwd : Directed A B d) (bwd : Directed B A d) : L ≤ 4*d := by
  induction ds using List.reverseRecOn with
  | nil => change L ≤ 1 at limit; omega
  | append_singleton ds p ih =>
    obtain ⟨q,o⟩ := p
    have rr : ∀ p∈ds,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have qtwo : 2 ≤ q := rad (q,o) (by simp)
    have qp : 0 < q := by omega
    by_cases short : L ≤ span ds
    · have cut (c : Bool) :
          (block (ds++[(q,o)]) c).filter (· < L)=(block ds c).filter (· < L) := by
        ext z
        by_cases h : z < L
        · simp [h,snoc_low_iff ds rr qp o c (h.trans_le short)]
        · simp [h]
      exact ih rr short (left.trans (cut true)) (right.trans (cut false))
    rw [span_snoc] at limit
    cases o
    · exact snoc_width ds false rr (by omega) limit right left same.symm bwd
    · exact snoc_width ds true rr (by omega) limit left right same fwd

theorem strict_width {L d : ℕ} {A B : Finset ℕ} (dpos : 0 < d) (hu : UniqueCross A B)
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) (sa : ∀ x∈A,x < L) (sb : ∀ x∈B,x < L)
    (same : A.card=B.card) (fwd : Directed A B d) (bwd : Directed B A d) : L ≤ 4*d := by
  by_cases zz : L=0
  · simp [zz]
  obtain ⟨x,hx,y,hy,h⟩ := hc 0 (by omega)
  have x0 : x=0 := by omega
  have y0 : y=0 := by omega
  obtain ⟨ds,limit,rad,rep⟩ := finite_digits L A B (x0 ▸ hx) (y0 ▸ hy) hu hc
  have ident (S : Finset ℕ) (c : Bool) (sup : ∀ x∈S,x < L)
      (iff : ∀ n < L,n∈S ↔ allowed ds c n) : S=(block ds c).filter (· < L) := by
    ext n
    by_cases hn : n < L
    · simp [hn,block_iff_allowed ds rad,iff n hn]
    · have hs : n∉S := fun h => hn (sup n h)
      simp [hn,hs]
  exact word_width ds dpos rad limit (ident A true sa (fun n hn => (rep n hn).1))
    (ident B false sb (fun n hn => (rep n hn).2)) same fwd bwd

theorem closed_width {L d : ℕ} (A B : Finset ℕ) (dpos : 0 < d) (hu : UniqueCross A B)
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) (sa : ∀ x∈A,x ≤ L) (sb : ∀ x∈B,x ≤ L)
    (same : A.card=B.card) (fwd : Directed A B d) (bwd : Directed B A d) : L ≤ 4*d := by
  by_cases zero : L=0
  · simp [zero]
  obtain ⟨x,hx,y,hy,hs⟩ := hc 0 (by omega)
  have x0 : x=0 := by omega
  have y0 : y=0 := by omega
  by_cases last : L∈A ∨ L∈B
  · have more : ∀ n < L+1,∃ x∈A,∃ y∈B,x+y=n := by
      intro n hn
      by_cases h : n < L
      · exact hc n h
      have nL : n=L := by omega
      rcases last with l|l
      · exact ⟨L,l,0,y0 ▸ hy,by omega⟩
      · exact ⟨0,x0 ▸ hx,L,l,by omega⟩
    exact (Nat.le_succ _).trans (strict_width dpos hu more
      (fun x hx => Nat.lt_succ_of_le (sa x hx)) (fun x hx => Nat.lt_succ_of_le (sb x hx)) same fwd bwd)
  · apply strict_width dpos hu hc _ _ same fwd bwd
    · intro x hx
      have h := sa x hx
      have : x≠L := fun e => last (Or.inl (e ▸ hx))
      omega
    · intro x hx
      have h := sb x hx
      have : x≠L := fun e => last (Or.inr (e ▸ hx))
      omega

theorem directed_equiv {A B : Finset ℕ} {d : ℕ} (e : A ≃ B)
    (bounds : ∀ x : A, (x:ℕ) ≤ (e x:ℕ)+d ∧ (e x:ℕ) ≤ (x:ℕ)+d) : Directed A B d := by
  classical
  let f (x : ℕ) := if hx : x∈A then (e ⟨x,hx⟩ : ℕ) else 0
  refine ⟨f,?_,?_⟩
  · intro x hx y hy he
    change x∈A at hx
    change y∈A at hy
    have eq : (e ⟨x,hx⟩ : ℕ)=(e ⟨y,hy⟩ : ℕ) := by simpa [f,hx,hy] using he
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  · intro x hx
    simpa [f,hx] using And.intro (e ⟨x,hx⟩).property (bounds ⟨x,hx⟩)

/-- The final sharp rank bound with the sorted indices in its statement.
Both support inequalities allow the extra endpoint L. No self cap is used. -/
theorem rank_width {L d : ℕ} (A B : Finset ℕ) (dpos : 0 < d) (hu : UniqueCross A B)
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) (sa : ∀ x∈A,x ≤ L) (sb : ∀ x∈B,x ≤ L)
    (same : A.card=B.card) (close : ∀ i : Fin A.card,
      A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin same.symm i+d ∧
      B.orderEmbOfFin same.symm i ≤ A.orderEmbOfFin rfl i+d) : L ≤ 4*d := by
  let e : A ≃ B := (A.orderIsoOfFin rfl).symm.toEquiv.trans (B.orderIsoOfFin same.symm).toEquiv
  have near (x : A) : (x:ℕ) ≤ (e x:ℕ)+d ∧ (e x:ℕ) ≤ (x:ℕ)+d := by
    let i:Fin A.card:=(A.orderIsoOfFin rfl).symm x
    have hx : A.orderEmbOfFin rfl i=(x:ℕ) :=
      congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply x)
    have H:=close i
    rw [hx] at H
    exact H
  apply closed_width A B dpos hu hc sa sb same (directed_equiv e near)
  apply directed_equiv e.symm
  intro y
  have H:=(near (e.symm y)).symm
  simpa using H

#print axioms rank_width
end FiniteET
