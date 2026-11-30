module

public import Counting

@[expose] public section

open Finset
namespace TriangularThree
noncomputable section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

/-- 有限加法群の順序付き三項ファイバー。 -/
def solutions {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (u : G) :=
  (S ×ˢ (S ×ˢ S)).filter fun t ↦ t.1 + t.2.1 + t.2.2 = u

@[simp] theorem mem_solutions {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {a b c u : G} :
    (a,b,c) ∈ solutions S u ↔ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a+b+c=u := by
  simp [solutions, and_left_comm, and_comm]

def extend (S : Finset X) (B : Finset Y) (f : X → Y) : Finset (X × Y) :=
  (S ×ˢ B).image fun t ↦ (t.1,t.2+f t.1)

omit [AddCommGroup X] in
@[simp] theorem mem_extend {S : Finset X} {B : Finset Y} {f : X → Y} {x : X} {y : Y} :
    (x,y) ∈ extend S B f ↔ x ∈ S ∧ y-f x ∈ B := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    cases he
    simpa using And.intro ha hb
  · rintro ⟨hx,hy⟩
    exact mem_image.mpr ⟨(x,y-f x),mem_product.mpr ⟨hx,hy⟩,by simp⟩

/-- 任意の接頭部依存シフトで三項被覆が一段進む。 -/
theorem extend_cover {S : Finset X} {B : Finset Y} (f : X → Y)
    (hs : ∀ x, (solutions S x).Nonempty) (hb : ∀ y, (solutions B y).Nonempty)
    (v : X × Y) : (solutions (extend S B f) v).Nonempty := by
  rcases v with ⟨x,y⟩
  obtain ⟨⟨a,b,c⟩,H⟩ := hs x
  obtain ⟨ha,hb',hc,hx⟩ := mem_solutions.mp H
  obtain ⟨⟨u,v,w⟩,J⟩ := hb (y-(f a+f b+f c))
  obtain ⟨hu,hv,hw,hy⟩ := mem_solutions.mp J
  refine ⟨((a,u+f a),(b,v+f b),(c,w+f c)),mem_solutions.mpr ⟨?_,?_,?_,?_⟩⟩
  · simpa using And.intro ha hu
  · simpa using And.intro hb' hv
  · simpa using And.intro hc hw
  · apply Prod.ext
    · exact hx
    · change u+f a+(v+f b)+(w+f c)=y
      rw [eq_sub_iff_add_eq] at hy
      convert hy using 1
      abel

/-- 接頭部が同じ場合も含む一段の正確な三項上界。 -/
theorem extend_bound {S : Finset X} {B : Finset Y} (f : X → Y) (K : ℕ)
    (hb : ∀ y, (solutions B y).card ≤ K) (v : X × Y) :
    (solutions (extend S B f) v).card ≤ (solutions S v.1).card * K := by
  classical
  let π : (X × Y) × (X × Y) × (X × Y) → X × X × X := fun t ↦
    (t.1.1,t.2.1.1,t.2.2.1)
  apply LogBound.card_le_of_fibers _ _ π
  · rintro ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩⟩ ht
    obtain ⟨ha,hb',hc,he⟩ := mem_solutions.mp ht
    exact mem_solutions.mpr ⟨(mem_extend.mp ha).1,(mem_extend.mp hb').1,
      (mem_extend.mp hc).1,congrArg Prod.fst he⟩
  · rintro ⟨a,b,c⟩ _
    apply le_trans _ (hb (v.2-(f a+f b+f c)))
    let g : (X × Y) × (X × Y) × (X × Y) → Y × Y × Y := fun t ↦
      (t.1.2-f a,t.2.1.2-f b,t.2.2.2-f c)
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨⟨a',i⟩,⟨b',j⟩,⟨c',k⟩⟩ ht
      obtain ⟨ht,hπ⟩ := mem_filter.mp ht
      change (a', b', c') = (a,b,c) at hπ
      cases hπ
      obtain ⟨ha,hb',hc,he⟩ := mem_solutions.mp ht
      apply mem_solutions.mpr
      refine ⟨(mem_extend.mp ha).2,(mem_extend.mp hb').2,(mem_extend.mp hc).2,?_⟩
      have hy : i+j+k=v.2 := congrArg Prod.snd he
      rw [← hy]
      dsimp [g]
      abel
    · rintro ⟨⟨a',i⟩,⟨b',j⟩,⟨c',k⟩⟩ ht ⟨⟨a'',l⟩,⟨b'',m⟩,⟨c'',n⟩⟩ ht' he
      have hπ := (mem_filter.mp ht).2
      have hπ' := (mem_filter.mp ht').2
      change (a',b',c')=(a,b,c) at hπ
      change (a'',b'',c'')=(a,b,c) at hπ'
      cases hπ
      cases hπ'
      simpa [g] using he

#print axioms extend_cover
#print axioms extend_bound
end
end TriangularThree
