module

public import BlockTables
public import GoodCoordinates

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- An affine line meets any complete triangular table in at most six points. -/
theorem paths_line {d : ℕ} (s : Finset K) (hs : RowBasis s) (F : Menu K d)
    (S : Finset (Word K d)) (line : OnLine K S) (inside : S ⊆ paths s F) : S.card ≤ 6 := by
  classical
  obtain ⟨a,h,hline⟩ := line
  by_cases h0 : h = 0
  · have sub : S ⊆ {a} := by
      intro z hz
      obtain ⟨t,ht⟩ := hline z hz
      simp [ht,h0]
    exact (card_le_card sub).trans (by simp)
  let Z := univ.filter (fun t : K ↦ a+t • h ∈ S)
  have sub : S ⊆ Z.image (fun t : K ↦ a+t • h) := by
    intro z hz
    obtain ⟨t,ht⟩ := hline z hz
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht ▸ hz⟩, ht.symm⟩
  have mov : ∃ i, (h i).1 ≠ 0 ∨ (h i).2 ≠ 0 := by
    by_contra! hn
    exact h0 (funext fun i ↦ Prod.ext (hn i).1 (hn i).2)
  calc
    S.card ≤ Z.card := (card_le_card sub).trans card_image_le
    _ ≤ 2*s.card := by
      apply LogBoundCore.triangular_line_cap Z s (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun i ↦ (h i).1) (fun i ↦ (h i).2) F hs.nonzero mov
      intro t ht i
      have hz := (mem_filter.mp (inside (mem_filter.mp ht).2)).2 i
      obtain ⟨c,hc,hc'⟩ := mem_planeRow.mp hz
      refine ⟨c,hc,?_⟩
      convert hc' using 1 <;> simp [Pi.add_apply,Pi.smul_apply,mul_comm]
      congr 2
      funext j
      apply Prod.ext <;> dsimp [takeWord]
      all_goals rw [mul_comm t]; rfl
    _ ≤ 6 := by have := hs.small; omega

def reflected {p : ℕ} [Fact p.Prime] (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (v : Space p) := D.image (fun a ↦ G (v-a))

theorem reflected_fiber {p i : ℕ} [Fact p.Prime] (hi : i ≤ 16) (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (v : Space p) (q : Word (ZMod p) i) :
    fiber (reflected D G v) (fun z ↦ takeWord z hi) q =
      (prefixFiber hi D G (takeWord (G v) hi - q)).image (fun a ↦ G (v-a)) := by
  classical
  have eqp (a : Space p) : takeWord (G (v-a)) hi = q ↔
      takeWord (G a) hi = takeWord (G v) hi-q := by
    rw [map_sub]
    change takeWord (G v) hi - takeWord (G a) hi = q ↔ _
    constructor <;> intro hh <;> abel_nf at * <;> linear_combination (norm := abel) -hh
  ext u
  simp only [fiber,reflected,prefixFiber,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hq⟩
    exact ⟨a,⟨ha,(eqp a).mp hq⟩,rfl⟩
  · rintro ⟨a,⟨ha,hq⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,(eqp a).mpr hq⟩

theorem reflected_line {p : ℕ} [Fact p.Prime] {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} {B : ℕ} (good : GoodCoordinates D G B)
    (v : Space p) (q : Word (ZMod p) 13) :
    OnLine (ZMod p) (fiber (reflected D G v) (fun z ↦ takeWord z (by decide : 13 ≤ 16)) q) := by
  rw [reflected_fiber]
  obtain ⟨a,h,hline⟩ := good.terminal (takeWord (G v) (by decide : 13 ≤ 16) - q)
  refine ⟨G (v-a), -G h, ?_⟩
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨t,rfl⟩ := hline c hc
  exact ⟨t,by simp [map_sub,map_add,map_smul]; abel⟩

theorem first_four {p : ℕ} [Fact p.Prime] {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} {B : ℕ} (good : GoodCoordinates D G B)
    (s : Finset (ZMod p)) (hs : RowBasis s) (v : Space p) :
    (live s (fun _ _ ↦ 0) 4 (reflected D G v)).card ≤ 81*B*p^12 := by
  classical
  let W := reflected D G v
  let S := live s (fun _ _ ↦ 0) 4 W
  let pref (z : Space p) := takeWord z (by decide : 4 ≤ 16)
  let box : Finset (Word (ZMod p) 4) := Fintype.piFinset (fun _ ↦ planeRow s 0)
  have maps (z : Space p) (hz : z ∈ S) : pref z ∈ box := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (mem_live.mp hz).2 ⟨i.val,by omega⟩ i.isLt
  have cap (q : Word (ZMod p) 4) : (S.filter fun z ↦ pref z = q).card ≤ B*p^8 := by
    have sub : (S.filter fun z ↦ pref z = q) ⊆ fiber W pref q :=
      fun z hz ↦ mem_filter.mpr ⟨(mem_live.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    apply (card_le_card sub).trans
    dsimp only [W,pref]
    rw [reflected_fiber]
    exact card_image_le.trans (good.four _)
  have size := row_card s 0
  rw [ZMod.card] at size
  calc
    S.card ≤ box.card*(B*p^8) := card_le_of_fibers S box pref _ maps (fun q _ ↦ cap q)
    _ ≤ (p*3)^4 * (B*p^8) := by
      dsimp [box]
      simp only [Fintype.card_piFinset, prod_const,card_univ,Fintype.card_fin]
      gcongr
      exact size.trans (Nat.mul_le_mul_left _ hs.small)
    _ = _ := by ring

#print axioms paths_line
#print axioms first_four
end
end LogBound
