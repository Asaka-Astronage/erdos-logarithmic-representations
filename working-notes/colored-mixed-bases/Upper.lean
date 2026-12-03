import Unique

namespace FiniteET

open Finset

def radixSide (q : ℕ) (owner color : Bool) : Finset ℕ :=
  if owner = color then range q else {0}

def block : Digits → Bool → Finset ℕ
  | [], _ => {0}
  | (q,owner)::rest, c => pack q (radixSide q owner c) (block rest c)

theorem pack_zero_high (M : ℕ) (P : Finset ℕ) : pack M P {0}=P := by
  ext x
  simp [mem_pack]

theorem pack_zero_low (P : Finset ℕ) : pack 1 {0} P=P := by
  ext x
  simp [mem_pack]

theorem pack_assoc (m n : ℕ) (P Q H : Finset ℕ) :
    pack m P (pack n Q H) = pack (m*n) (pack m P Q) H := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,r,hr,rfl⟩ := mem_pack.mp hx
    obtain ⟨c,hc,s,hs,rfl⟩ := mem_pack.mp hb
    exact mem_pack.mpr ⟨c,hc,m*s+r,mem_pack.mpr ⟨s,hs,r,hr,rfl⟩,by ring⟩
  · intro hx
    obtain ⟨c,hc,t,ht,rfl⟩ := mem_pack.mp hx
    obtain ⟨s,hs,r,hr,rfl⟩ := mem_pack.mp ht
    exact mem_pack.mpr ⟨n*c+s,mem_pack.mpr ⟨c,hc,s,hs,rfl⟩,r,hr,by ring⟩

theorem block_snoc (ds : Digits) (q : ℕ) (o c : Bool) :
    block (ds++[(q,o)]) c = pack (span ds) (block ds c) (radixSide q o c) := by
  induction ds with
  | nil => simp [block,span,pack_zero_low,pack_zero_high]
  | cons p rest ih =>
    obtain ⟨s,e⟩ := p
    simp [block,span,ih,pack_assoc]

theorem span_snoc (ds : Digits) (q : ℕ) (o : Bool) :
    span (ds++[(q,o)])=span ds*q := by
  induction ds with
  | nil => simp [span]
  | cons p rest ih =>
    obtain ⟨s,e⟩ := p
    simp [span,ih,Nat.mul_assoc]

theorem block_iff_allowed (ds : Digits) (rad : ∀ p∈ds,2 ≤ p.1) (c : Bool) (n : ℕ) :
    n∈block ds c ↔ allowed ds c n := by
  induction ds generalizing n with
  | nil => simp [block,allowed]
  | cons p rest ih =>
    obtain ⟨q,o⟩ := p
    have hq₂ : 2 ≤ q := rad _ (List.mem_cons_self ..)
    have hq : 0 < q := by omega
    have rr : ∀ p∈rest, 2 ≤ p.1 := fun p hp => rad p (List.mem_cons_of_mem _ hp)
    have hl : ∀ r∈radixSide q o c, r < q := by
      intro r h
      by_cases e : o=c
      · simpa [radixSide,e] using h
      · have : r=0 := by simpa [radixSide,e] using h
        omega
    have rem : n%q∈radixSide q o c ↔ o=c ∨ n%q=0 := by
      by_cases e : o=c <;> simp [radixSide,e,Nat.mod_lt _ hq]
    change n∈pack q (radixSide q o c) (block rest c) ↔ _
    constructor
    · intro hn
      have hd := decode hq hl hn
      exact ⟨rem.mp hd.2,(ih rr _).mp hd.1⟩
    · rintro ⟨h₁,h₂⟩
      apply mem_pack.mpr
      exact ⟨n/q,(ih rr _).mpr h₂,n%q,rem.mpr h₁,by have := Nat.mod_add_div n q; omega⟩

/-- Only the properties needed by the upper bound: cardinality, coverage,
and the center of each full low block. -/
structure LowTile (m : ℕ) (X Y : Finset ℕ) : Prop where
  pos : 0 < m
  size : X.card*Y.card=m
  centerX : ∃ u < m, centered X u
  centerY : ∃ v < m, centered Y v
  cover : ∀ n < m, ∃ x∈X, ∃ y∈Y, x+y=n

theorem LowTile.swap {m : ℕ} {X Y : Finset ℕ} (t : LowTile m X Y) : LowTile m Y X := by
  refine ⟨t.pos,by rw [Nat.mul_comm,t.size],t.centerY,t.centerX,?_⟩
  intro n hn
  obtain ⟨x,hx,y,hy,h⟩ := t.cover n hn
  exact ⟨y,hy,x,hx,by omega⟩

theorem LowTile.grow {m q : ℕ} {X Y : Finset ℕ} (t : LowTile m X Y) (hq : 0 < q) :
    LowTile (m*q) (pack m X (range q)) Y := by
  obtain ⟨u,hu,hc⟩ := t.centerX
  obtain ⟨v,hv,hd⟩ := t.centerY
  have hmq : m ≤ m*q := by simpa using Nat.mul_le_mul_left m hq
  have hrec : m*(q-1)+m=m*q := by
    conv_rhs => rw [show q=(q-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  have cr : centered (range q) (q-1) := by
    intro x hx
    have := mem_range.mp hx
    exact ⟨by omega,mem_range.mpr (by omega)⟩
  refine ⟨Nat.mul_pos t.pos hq,?_,⟨_,by omega,pack_center cr hc⟩,
    ⟨v,by omega,hd⟩,?_⟩
  · rw [card_pack t.pos (fun x hx => (hc x hx).1.trans_lt hu),card_range,
      Nat.mul_assoc,t.size,Nat.mul_comm]
  · intro n hn
    obtain ⟨x,hx,y,hy,h⟩ := t.cover (n%m) (Nat.mod_lt _ t.pos)
    have hq' : n/m < q := (Nat.div_lt_iff_lt_mul t.pos).mpr (by rwa [Nat.mul_comm])
    refine ⟨m*(n/m)+x,mem_pack.mpr ⟨_,mem_range.mpr hq',_,hx,rfl⟩,y,hy,?_⟩
    have := Nat.mod_add_div n m
    omega

theorem tile_of_digits (ds : Digits) (rad : ∀ p∈ds,2 ≤ p.1) (c : Bool) :
    LowTile (span ds) (block ds c) (block ds (!c)) := by
  induction ds using List.reverseRecOn with
  | nil =>
    refine ⟨by decide,by simp [span,block],⟨0,by decide,?_⟩,⟨0,by decide,?_⟩,?_⟩
    · simp [centered,block]
    · simp [centered,block]
    · intro n hn
      have n0 : n=0 := by simpa [span] using hn
      simp [block,n0]
  | append_singleton ds p ih =>
    obtain ⟨q,o⟩ := p
    have rr : ∀ p∈ds,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have hq₂ : 2 ≤ q := rad (q,o) (by simp)
    have hq : 0 < q := by omega
    have dt := ih rr
    rw [span_snoc,block_snoc,block_snoc]
    by_cases eq : o=c
    · have ne : o ≠ !c := by cases c <;> simp_all
      simpa [radixSide,eq,ne,pack_zero_high] using dt.grow hq
    · have yes : o= !c := by cases o <;> cases c <;> simp_all
      simpa [radixSide,eq,yes,pack_zero_high] using (dt.swap.grow hq).swap

theorem tail_count {m r : ℕ} {X Y : Finset ℕ} (tile : LowTile m X Y) (hr : r ≤ m) :
    r ≤ (X.filter (· < r)).card*Y.card := by
  let Z:=X.filter (· < r)
  let Q:=(Z ×ˢ Y).image fun p => p.1+p.2
  have sub : range r⊆Q := by
    intro n hn
    have hnr := mem_range.mp hn
    obtain ⟨x,hx,y,hy,h⟩ := tile.cover n (hnr.trans_le hr)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,hy⟩,h⟩
  calc
    r=(range r).card := (card_range _).symm
    _ ≤ Q.card := card_le_card sub
    _ ≤ (Z ×ˢ Y).card := card_image_le
    _ = _ := card_product _ _

theorem mem_from_remainder {m q z : ℕ} {X : Finset ℕ} (hm : 0 < m)
    (hz : z < m*q) (hr : z%m∈X) : z∈pack m X (range q) := by
  have hq : z/m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  exact mem_pack.mpr ⟨z/m,mem_range.mpr hq,z%m,hr,by have := Nat.mod_add_div z m; omega⟩

theorem prefix_budgets {L m g h : ℕ} {A B X Y : Finset ℕ} (tile : LowTile m X Y) (hm : m < L)
    (ares : ∀ z < L,z%m∈X → z∈A) (bsub : Y⊆B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) :
    L/m*X.card ≤ 2*g ∧ 2*(X.filter (· < L%m)).card+(L/m-1)*X.card ≤ 2*g ∧ Y.card ≤ 2*h := by
  let k:=L/m
  let r:=L%m
  have hdec : r+m*k=L := Nat.mod_add_div _ _
  have hk : 0 < k := Nat.div_pos hm.le tile.pos
  obtain ⟨u,hu,hc⟩ := tile.centerX
  obtain ⟨v,hv,hd⟩ := tile.centerY
  have low : ∀ x∈X,x < m := fun x hx => (hc x hx).1.trans_lt hu
  have whole : pack m X (range k)⊆A := by
    intro z hz
    obtain ⟨j,hj,x,hx,rfl⟩ := mem_pack.mp hz
    have hjk := mem_range.mp hj
    have step := Nat.mul_le_mul_left m hjk
    rw [Nat.mul_succ] at step
    have hx' := low x hx
    apply ares _ (by omega)
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt hx'] using hx
  have tail : ∀ x∈X.filter (· < r),m*k+x∈A := by
    intro x hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    apply ares _ (by omega)
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt (low x hx)] using hx
  have budget := copy_budget hu hk hc (filter_subset (· < r) X) whole tail ca
  exact ⟨budget.1,budget.2,(center_bound bsub hd).trans (Nat.mul_le_mul_left 2 (cb v))⟩

theorem large_quotient {L m g h : ℕ} {A B X Y : Finset ℕ} (tile : LowTile m X Y)
    (hm : m < L) (two : 2 ≤ L/m) (ares : ∀ z < L,z%m∈X → z∈A) (bsub : Y⊆B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  obtain ⟨h₁,h₂,h₃⟩ := prefix_budgets tile hm ares bsub ca cb
  have count := tail_count tile (Nat.mod_lt L tile.pos).le
  have h := many_blocks two h₁ h₃ h₂ count
  rw [Nat.mul_assoc,tile.size,Nat.mul_comm (L/m),Nat.add_comm,Nat.mod_add_div] at h
  exact h

theorem small_complete_low {L m g h : ℕ} {A B X Y : Finset ℕ} (tile : LowTile m X Y)
    (hm : m < L) (one : L/m=1) (small : X.card ≤ g)
    (ares : ∀ z < L,z%m∈X → z∈A) (bsub : Y⊆B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  have y := (prefix_budgets tile hm ares bsub ca cb).2.2
  have total := Nat.mul_le_mul small y
  rw [tile.size] at total
  have hdec:=Nat.mod_add_div L m
  rw [one,Nat.mul_one] at hdec
  have hr := Nat.mod_lt L tile.pos
  nlinarith

theorem active_top {L g h : ℕ} {A B : Finset ℕ} (ds : Digits) (c : Bool)
    (hg : 0 < g) (rad : ∀ p∈ds,2 ≤ p.1) (hm : span ds < L)
    (ares : ∀ z < L, z%span ds∈block ds c → z∈A) (bsub : block ds (!c)⊆B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  have tile := tile_of_digits ds rad c
  have hq : 0 < L/span ds := Nat.div_pos hm.le tile.pos
  by_cases two : 2 ≤ L/span ds
  · exact large_quotient tile hm two ares bsub ca cb
  have one : L/span ds=1 := by omega
  by_cases small : (block ds c).card ≤ g
  · exact small_complete_low tile hm one small ares bsub ca cb
  -- When the last low digit is on the same side it combines with our
  -- top digit. In the other case the incomplete tail uses only low Y digits.
  cases ds using List.reverseRecOn with
  | nil => simp [block] at small; omega
  | append_singleton pre p =>
    obtain ⟨q,o⟩ := p
    have rr : ∀ p∈pre,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have hq₂ : 2 ≤ q := rad (q,o) (by simp)
    have low := tile_of_digits pre rr c
    let m:=span pre
    let X:=block pre c
    let Y:=block pre (!c)
    have mpos : 0 < m := low.pos
    have eqspan := span_snoc pre q o
    have mm : m*q < L := by simpa [m,eqspan] using hm
    have hmq : m ≤ m*q := by simpa using Nat.mul_le_mul_left m (show 1 ≤ q by omega)
    have hmL : m < L := by omega
    by_cases own : o=c
    · have neq : o≠ !c := by cases c <;> simp_all
      have sub : Y⊆B := by simpa [block_snoc,radixSide,neq,pack_zero_high,Y] using bsub
      have periodic : ∀ z < L,z%m∈X → z∈A := by
        intro z hz hx
        apply ares z hz
        rw [eqspan,block_snoc]
        simp only [radixSide,own,ite_true]
        apply mem_from_remainder mpos (Nat.mod_lt _ (Nat.mul_pos mpos (by omega)))
        have modmod : z%(m*q)%m=z%m := Nat.mod_mod_of_dvd _ (dvd_mul_right m q)
        simpa [m,X,modmod] using hx
      have twice : 2 ≤ L/m := (Nat.le_div_iff_mul_le mpos).mpr (by
        have := Nat.mul_le_mul_left m hq₂
        rw [Nat.mul_comm 2]
        omega)
      exact large_quotient low hmL twice periodic sub ca cb
    · have other : o= !c := by cases o <;> cases c <;> simp_all
      have hx : block (pre++[(q,o)]) c=X := by simp [block_snoc,radixSide,own,pack_zero_high,X]
      have hy : block (pre++[(q,o)]) (!c)=pack m Y (range q) := by simp [block_snoc,radixSide,other,m,Y]
      obtain ⟨h₁,h₂,h₃⟩ := prefix_budgets tile hm ares bsub ca cb
      rw [one,hx] at h₁ h₂
      rw [eqspan] at h₂
      rw [hy] at h₃
      simp only [Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at h₁ h₂
      obtain ⟨v,hv,hyc⟩ := low.centerY
      rw [card_pack mpos (fun y hy => (hyc y hy).1.trans_lt hv),card_range] at h₃
      have ysmall : Y.card ≤ h := by nlinarith [Nat.mul_le_mul_right Y.card hq₂]
      let r:=L%(m*q)
      have rsmall : r < m := by
        by_contra! hr
        obtain ⟨u,hu,hxc⟩ := low.centerX
        have f : X.filter (· < r)=X := filter_true_of_mem fun x xh => ((hxc x xh).1.trans_lt hu).trans_le hr
        rw [hx] at small
        change 2*(X.filter (· < r)).card ≤ 2*g at h₂
        rw [f] at h₂
        omega
      have count := tail_count low rsmall.le
      change r ≤ (X.filter (· < r)).card*Y.card at count
      change 2*(X.filter (· < r)).card ≤ 2*g at h₂
      have zsmall : (X.filter (· < r)).card ≤ g := by omega
      have remle : r ≤ g*h := count.trans (Nat.mul_le_mul zsmall ysmall)
      have ybig := (prefix_budgets tile hm ares bsub ca cb).2.2
      have total := Nat.mul_le_mul h₁ ybig
      rw [←hx,tile.size,eqspan] at total
      have decomp := Nat.mod_add_div L (m*q)
      have one' : L/(m*q)=1 := by simpa [m,eqspan] using one
      rw [one',Nat.mul_one] at decomp
      change r+m*q=L at decomp
      nlinarith


theorem subset_snoc (ds : Digits) {q : ℕ} (hq : 0 < q) (o c : Bool) :
    block ds c⊆block (ds++[(q,o)]) c := by
  intro x hx
  rw [block_snoc]
  have zero : 0∈radixSide q o c := by
    by_cases h : o=c <;> simp [radixSide,h,hq]
  exact mem_pack.mpr ⟨0,zero,x,hx,by simp⟩

theorem active_snoc {L g h q : ℕ} {A B : Finset ℕ} (ds : Digits) (o : Bool)
    (hg : 0 < g) (rad : ∀ p∈ds,2 ≤ p.1) (hm : span ds < L) (hq : 0 < q)
    (limit : L ≤ span ds*q)
    (left : ∀ n < L, n∈block (ds++[(q,o)]) o → n∈A)
    (right : ∀ n < L, n∈block (ds++[(q,o)]) (!o) → n∈B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  have tile := tile_of_digits ds rad o
  apply active_top ds o hg rad hm _ _ ca cb
  · intro z hz hmod
    apply left z hz
    rw [block_snoc]
    simp only [radixSide,ite_true]
    exact mem_from_remainder tile.pos (hz.trans_le limit) hmod
  · intro y hy
    obtain ⟨v,hv,ref⟩ := tile.centerY
    exact right y (((ref y hy).1.trans_lt hv).trans hm) (subset_snoc ds hq o (!o) hy)

theorem block_bound (ds : Digits) {g h L : ℕ} {A B : Finset ℕ} (hg : 0 < g) (hh : 0 < h)
    (rad : ∀ p∈ds,2 ≤ p.1) (limit : L ≤ span ds)
    (left : ∀ n < L,n∈block ds true → n∈A) (right : ∀ n < L,n∈block ds false → n∈B)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  induction ds using List.reverseRecOn with
  | nil =>
    change L ≤ 1 at limit
    exact limit.trans (by have := Nat.mul_pos hg hh; nlinarith)
  | append_singleton ds p ih =>
    obtain ⟨q,o⟩ := p
    have rr : ∀ p∈ds,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have hq₂ : 2 ≤ q := rad (q,o) (by simp)
    have hq : 0 < q := by omega
    by_cases short : L ≤ span ds
    · exact ih rr short (fun n hn hx => left n hn (subset_snoc ds hq o true hx))
        (fun n hn hy => right n hn (subset_snoc ds hq o false hy))
    rw [span_snoc] at limit
    cases o
    · have res := active_snoc ds false hh rr (by omega) hq limit right left cb ca
      nlinarith
    · exact active_snoc ds true hg rr (by omega) hq limit left right ca cb

/-- Any finite pair covering the initial interval, with cross multiplicity one
and respective unordered self caps g and h, has covered length at most 5gh. -/
theorem sharp_upper {L g h : ℕ} (A B : Finset ℕ) (hg : 0 < g) (hh : 0 < h)
    (hu : UniqueCross A B)
    (hc : ∀ n < L, ∃ x∈A, ∃ y∈B, x+y=n)
    (ca : ∀ n,(selfPairs A n).card ≤ g) (cb : ∀ n,(selfPairs B n).card ≤ h) : L ≤ 5*g*h := by
  by_cases zero : L=0
  · simp [zero]
  obtain ⟨x,hx,y,hy,hs⟩ := hc 0 (by omega)
  have x0 : x=0 := by omega
  have y0 : y=0 := by omega
  obtain ⟨ds,limit,rad,hrep⟩ := finite_digits L A B (x0 ▸ hx) (y0 ▸ hy) hu hc
  exact block_bound ds hg hh rad limit
    (fun n hn hx => (hrep n hn).1.mpr ((block_iff_allowed ds rad true n).mp hx))
    (fun n hn hy => (hrep n hn).2.mpr ((block_iff_allowed ds rad false n).mp hy)) ca cb

#print axioms sharp_upper

end FiniteET
