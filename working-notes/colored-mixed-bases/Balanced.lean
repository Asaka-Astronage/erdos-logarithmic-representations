import Upper

namespace FiniteET

open Finset

theorem snoc_low_iff (ds : Digits) (rad : ∀ p∈ds,2 ≤ p.1) {q z : ℕ} (hq : 0 < q)
    (o c : Bool) (hz : z < span ds) :
    z∈block (ds++[(q,o)]) c ↔ z∈block ds c := by
  constructor
  · intro h
    rw [block_snoc] at h
    have tile := tile_of_digits ds rad c
    obtain ⟨u,hu,ref⟩ := tile.centerX
    have low := (decode tile.pos (fun x hx => (ref x hx).1.trans_lt hu) h).2
    simpa [Nat.mod_eq_of_lt hz] using low
  · exact fun hz => subset_snoc ds hq o c hz

theorem one_centered (ds : Digits) (L : ℕ) (rad : ∀ p∈ds,2 ≤ p.1) :
    (∃ u,centered ((block ds true).filter (· < L)) u) ∨
    (∃ v,centered ((block ds false).filter (· < L)) v) := by
  induction ds using List.reverseRecOn with
  | nil =>
    left
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨hx,hlt⟩ := mem_filter.mp hx
    have x0 : x=0 := by simpa [block] using hx
    subst x
    simp [block,hlt]
  | append_singleton ds p ih =>
    obtain ⟨q,o⟩ := p
    have rr : ∀ p∈ds,2 ≤ p.1 := fun p hp => rad p (List.mem_append_left _ hp)
    have hq₂ : 2 ≤ q := rad (q,o) (by simp)
    have hq : 0 < q := by omega
    by_cases short : L ≤ span ds
    · have cuts (c : Bool) :
          (block (ds++[(q,o)]) c).filter (· < L)=(block ds c).filter (· < L) := by
        ext z
        by_cases hz : z < L
        · simp [hz,snoc_low_iff ds rr hq o c (hz.trans_le short)]
        · simp [hz]
      simpa only [cuts] using ih rr
    have tile := tile_of_digits ds rr o
    obtain ⟨v,hv,ref⟩ := tile.centerY
    have high : block (ds++[(q,o)]) (!o)=block ds (!o) := by
      have ne : o ≠ !o := by cases o <;> decide
      simp [block_snoc,radixSide,ne,pack_zero_high]
    have whole : (block ds (!o)).filter (· < L)=block ds (!o) :=
      filter_true_of_mem fun x hx => (ref x hx).1.trans_lt (by omega)
    have h : ∃ v, centered ((block (ds++[(q,o)]) (!o)).filter (· < L)) v := by
      rw [high,whole]
      exact ⟨_,ref⟩
    cases o
    · exact Or.inl h
    · exact Or.inr h

theorem cover_count {L : ℕ} {A B : Finset ℕ}
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) : L ≤ A.card*B.card := by
  let Q:=(A ×ˢ B).image fun p => p.1+p.2
  have sub : range L⊆Q := by
    intro n hn
    obtain ⟨x,hx,y,hy,h⟩ := hc n (mem_range.mp hn)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,h⟩
  calc
    L=(range L).card := (card_range _).symm
    _ ≤ Q.card := card_le_card sub
    _ ≤ (A ×ˢ B).card := card_image_le
    _ = _ := card_product _ _

theorem same_size_strict {L g : ℕ} {A B : Finset ℕ} (hu : UniqueCross A B)
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) (sa : ∀ x∈A,x < L) (sb : ∀ x∈B,x < L)
    (same : A.card=B.card) (ca : ∀ n,(selfPairs A n).card ≤ g)
    (cb : ∀ n,(selfPairs B n).card ≤ g) : L ≤ 4*g*g := by
  by_cases z : L=0
  · simp [z]
  obtain ⟨x,hx,y,hy,hs⟩ := hc 0 (by omega)
  have x0 : x=0 := by omega
  have y0 : y=0 := by omega
  obtain ⟨ds,_,rad,rep⟩ := finite_digits L A B (x0 ▸ hx) (y0 ▸ hy) hu hc
  have ident (S : Finset ℕ) (c : Bool) (sup : ∀ x∈S,x < L)
      (iff : ∀ n < L,n∈S ↔ allowed ds c n) :
      (block ds c).filter (· < L)=S := by
    ext n
    by_cases hn : n < L
    · simp [hn,block_iff_allowed ds rad,iff n hn]
    · have hs : n∉S := fun mem => hn (sup n mem)
      simp [hn,hs]
  have H := one_centered ds L rad
  rw [ident A true sa (fun n hn => (rep n hn).1),
      ident B false sb (fun n hn => (rep n hn).2)] at H
  have bound : A.card ≤ 2*g := by
    rcases H with ⟨u,h⟩|⟨v,h⟩
    · exact (center_bound (Finset.Subset.refl A) h).trans (Nat.mul_le_mul_left 2 (ca u))
    · rw [same]
      exact (center_bound (Finset.Subset.refl B) h).trans (Nat.mul_le_mul_left 2 (cb v))
  have ct := cover_count hc
  rw [←same] at ct
  nlinarith [Nat.mul_le_mul bound bound]

/-- The permitted support has one point beyond the covered interval. If it
is used, the opposite zero also represents that next integer. -/
theorem balanced_upper {L g : ℕ} (A B : Finset ℕ) (hu : UniqueCross A B)
    (hc : ∀ n < L,∃ x∈A,∃ y∈B,x+y=n) (sa : ∀ x∈A,x ≤ L) (sb : ∀ x∈B,x ≤ L)
    (same : A.card=B.card) (ca : ∀ n,(selfPairs A n).card ≤ g)
    (cb : ∀ n,(selfPairs B n).card ≤ g) : L ≤ 4*g*g := by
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
    exact (Nat.le_succ _).trans (same_size_strict hu more
      (fun x hx => Nat.lt_succ_of_le (sa x hx)) (fun x hx => Nat.lt_succ_of_le (sb x hx)) same ca cb)
  · apply same_size_strict hu hc _ _ same ca cb
    · intro x hx
      have h := sa x hx
      have : x≠L := fun e => last (Or.inl (e ▸ hx))
      omega
    · intro x hx
      have h := sb x hx
      have : x≠L := fun e => last (Or.inr (e ▸ hx))
      omega


/-- A fixed unordered sum is a matching, with at most one loop. -/
theorem half_card_self {S : Finset ℕ} {g : ℕ} (hg : S.card ≤ 2*g) (n : ℕ) :
    (selfPairs S n).card ≤ g := by
  let P:=selfPairs S n
  let left:=P.image Prod.fst
  let right:=P.image Prod.snd
  have cl : left.card=P.card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    have h₁ := (mem_self.mp hp).2.2.2
    have h₂ := (mem_self.mp hq).2.2.2
    change a=c at eq
    exact Prod.ext eq (by dsimp at h₁ h₂; omega)
  have cr : right.card=P.card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    have h₁ := (mem_self.mp hp).2.2.2
    have h₂ := (mem_self.mp hq).2.2.2
    change b=d at eq
    exact Prod.ext (by dsimp at h₁ h₂; omega) eq
  have sub : left ∪ right⊆S := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_self.mp hp).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_self.mp hp).2.1
  have loops : left ∩ right⊆{n/2} := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    obtain ⟨⟨a,b⟩,hp,h₁⟩ := mem_image.mp hl
    obtain ⟨⟨c,d⟩,hq,h₂⟩ := mem_image.mp hr
    obtain ⟨_,_,hab,hs⟩ := mem_self.mp hp
    obtain ⟨_,_,hcd,ht⟩ := mem_self.mp hq
    dsimp at h₁ h₂ hab hcd hs ht
    exact mem_singleton.mpr (by omega)
  have h := card_union_add_card_inter left right
  have l := card_le_card loops
  have b := card_le_card sub
  rw [card_singleton] at l
  rw [cl,cr] at h
  change P.card ≤ g
  omega

def balancedA (g : ℕ) := pack (g*(2*g)) (range g) (range 2)
def balancedB (g : ℕ) := lowB g (2*g)

theorem balanced_size {g : ℕ} (hg : 0 < g) :
    (balancedA g).card=2*g ∧ (balancedB g).card=2*g := by
  have htwo : 0 < 2*g := by omega
  have hm := Nat.mul_pos hg htwo
  have gm : g ≤ g*(2*g) := by simpa using Nat.mul_le_mul_left g htwo
  constructor
  · unfold balancedA
    rw [card_pack hm (fun x hx => (mem_range.mp hx).trans_le gm),card_range,card_range]
  · unfold balancedB lowB
    rw [card_image_of_injOn,card_range]
    intro a _ b _ e
    exact Nat.mul_left_cancel hg e

theorem balanced_unique {g : ℕ} (hg : 0 < g) : UniqueCross (balancedA g) (balancedB g) := by
  let M:=g*(2*g)
  have hm : 0 < M := Nat.mul_pos hg (by omega)
  intro x hx y hy z hz w hw eq
  obtain ⟨i,_,p,hp,rfl⟩ := mem_pack.mp hx
  obtain ⟨j,_,q,hq,rfl⟩ := mem_pack.mp hz
  have pl : p+y < M := rem_small hp hy
  have ql : q+w < M := rem_small hq hw
  change M*i+p+y=M*j+q+w at eq
  rw [Nat.add_assoc,Nat.add_assoc] at eq
  have high := congrArg (·/M) eq
  simp [Nat.mul_add_div hm,Nat.div_eq_of_lt pl,Nat.div_eq_of_lt ql] at high
  have ij : i=j := high
  subst j
  have lo : p+y=q+w := by omega
  obtain ⟨s,_,rfl⟩ := mem_image.mp hy
  obtain ⟨t,_,rfl⟩ := mem_image.mp hw
  have e := congrArg (·%g) lo
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hp),
    Nat.mod_eq_of_lt (mem_range.mp hq)] at e
  change M*i+p=M*i+q ∧ _=_
  constructor <;> omega

theorem balanced_cover {g n : ℕ} (hg : 0 < g) (hn : n < 4*g*g) :
    ∃ x∈balancedA g, ∃ y∈balancedB g,x+y=n := by
  let M:=g*(2*g)
  have hm : 0 < M := Nat.mul_pos hg (by omega)
  have r : n%M < M := Nat.mod_lt n hm
  have hi : n/M < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by dsimp [M]; nlinarith)
  have hj : n%M/g < 2*g := (Nat.div_lt_iff_lt_mul hg).mpr (by simpa [M,Nat.mul_comm] using r)
  refine ⟨M*(n/M)+(n%M%g),mem_pack.mpr ⟨_,mem_range.mpr hi,_,mem_range.mpr (Nat.mod_lt _ hg),rfl⟩,
    g*(n%M/g),mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩,?_⟩
  have H:=Nat.mod_add_div (n%M) g
  have G:=Nat.mod_add_div n M
  omega

theorem balanced_caps {g : ℕ} (hg : 0 < g) (n : ℕ) :
    (selfPairs (balancedA g) n).card ≤ g ∧ (selfPairs (balancedB g) n).card ≤ g :=
  ⟨half_card_self (balanced_size hg).1.le n,half_card_self (balanced_size hg).2.le n⟩

def rankA (g i : ℕ) : ℕ := if i < g then i else g*(2*g)+(i-g)

theorem ranked_construction {g : ℕ} (hg : 0 < g) :
    (range (2*g)).image (rankA g)=balancedA g ∧
    (range (2*g)).image (g*·)=balancedB g ∧
    (∀ i j, i < j → j < 2*g → rankA g i < rankA g j ∧ g*i < g*j) ∧
    (∀ i < 2*g, rankA g i ≤ g*i+g*g ∧ g*i ≤ rankA g i+g*g) := by
  have htwo : 0 < 2*g := by omega
  have gm : g ≤ g*(2*g) := by simpa using Nat.mul_le_mul_left g htwo
  refine ⟨?_,rfl,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have ilt := mem_range.mp hi
      by_cases il : i < g
      · exact mem_pack.mpr ⟨0,by decide,i,mem_range.mpr il,by simp [rankA,il]⟩
      · exact mem_pack.mpr ⟨1,by decide,i-g,mem_range.mpr (by omega),by simp [rankA,il]⟩
    · intro hz
      obtain ⟨c,hc,p,hp,rfl⟩ := mem_pack.mp hz
      have high : c < 2 := mem_range.mp hc
      have pl := mem_range.mp hp
      interval_cases c
      · exact mem_image.mpr ⟨p,mem_range.mpr (by omega),by simp [rankA,pl]⟩
      · exact mem_image.mpr ⟨g+p,mem_range.mpr (by omega),by simp [rankA]⟩
  · intro i j hij hj
    refine ⟨?_,Nat.mul_lt_mul_of_pos_left hij hg⟩
    by_cases il : i < g <;> by_cases jl : j < g <;> simp [rankA,il,jl] <;> omega
  · intro i hi
    by_cases small : i < g
    · have H := Nat.mul_le_mul_left g small.le
      have hi' : i ≤ g*i := by simpa using Nat.mul_le_mul_right i hg
      simp only [rankA,small,ite_true]
      omega
    · have hle : g*i ≤ g*(2*g) := Nat.mul_le_mul_left g hi.le
      have lower : i-g ≤ g*(i-g) := by simpa using Nat.mul_le_mul_right (i-g) hg
      have e : g*i=g*g+g*(i-g) := by rw [←Nat.mul_add,show g+(i-g)=i by omega]
      simp only [rankA,small,ite_false]
      constructor <;> nlinarith

#print axioms balanced_upper
#print axioms balanced_size
#print axioms balanced_unique
#print axioms balanced_cover
#print axioms ranked_construction
#print axioms balanced_caps

end FiniteET
