module

public import Coordinates

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Points in W passing the conditions before depth l. -/
def through {d : ℕ} (s : Finset K) (F : Menu K d) (l : ℕ) (z : Word K d) : Prop :=
  ∀ i : Fin d, i.val < l → z i ∈ planeRow s (F i (takeWord z i.isLt.le))

def live {d : ℕ} (s : Finset K) (F : Menu K d) (l : ℕ) (W : Finset (Word K d)) :=
  W.filter (fun z ↦ ∀ i : Fin d, i.val < l → z i ∈ planeRow s (F i (takeWord z i.isLt.le)))

@[simp] theorem mem_live {d l : ℕ} {s : Finset K} {F : Menu K d} {W : Finset (Word K d)}
    {z : Word K d} : z ∈ live s F l W ↔ z ∈ W ∧ through s F l z := mem_filter

abbrev Offsets (K : Type*) (k : ℕ) := Fin k → K

def putBlock {d l k : ℕ} (F : Menu K d) (f : Word K l → Offsets K k) : Menu K d :=
  fun i q ↦ if h : l ≤ i.val ∧ i.val < l+k then
    f (takeWord q h.1) ⟨i.val-l,by omega⟩ else F i q

def blockWord {K : Type*} {d l k : ℕ} (h : l+k ≤ d) (z : Word K d) : Word K k :=
  fun j ↦ z ⟨l+j.val,by omega⟩

def accepts {k : ℕ} (s : Finset K) (b : Word K k) (a : Offsets K k) : Prop :=
  ∀ j, b j ∈ planeRow s (a j)

theorem through_block {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (f : Word K l → Offsets K k) (z : Word K d) :
    through s (putBlock F f) (l+k) z ↔ through s F l z ∧
      accepts s (blockWord h z) (f (takeWord z (show l ≤ d by omega))) := by
  have old (i : Fin d) (hi : i.val < l) :
      putBlock F f i (takeWord z i.isLt.le) = F i (takeWord z i.isLt.le) := by
    simp [putBlock,not_le.mpr hi]
  have new (i : Fin d) (h1 : l ≤ i.val) (h2 : i.val < l+k) :
      putBlock F f i (takeWord z i.isLt.le) =
      f (takeWord z (show l ≤ d by omega)) ⟨i.val-l,by omega⟩ := by
    simp only [putBlock, h1, h2, and_self, dite_true]
    rfl
  constructor
  · intro hz
    refine ⟨fun i hi ↦ (old i hi) ▸ hz i (by omega), fun j ↦ ?_⟩
    let i : Fin d := ⟨l+j.val,by omega⟩
    have hi : i.val < l+k := by dsimp [i]; omega
    have hzi := hz i hi
    rw [new i (by dsimp [i]; omega) hi] at hzi
    simpa [blockWord,i] using hzi
  · rintro ⟨hold,hnew⟩ i hi
    by_cases h1 : i.val < l
    · rw [old i h1]; exact hold i h1
    · have hle : l ≤ i.val := by omega
      rw [new i hle hi]
      let j : Fin k := ⟨i.val-l,by omega⟩
      have eqi : (⟨l+j.val,by dsimp [j]; omega⟩ : Fin d) = i := Fin.ext (by dsimp [j]; omega)
      simpa only [blockWord,eqi] using hnew j

theorem row_card (s : Finset K) (c : K) : (planeRow s c).card ≤ Fintype.card K * s.card := by
  have cover : planeRow s c ⊆ ((univ : Finset K) ×ˢ s).image
      (fun u ↦ (u.1,u.2*u.1^2+c)) := by
    rintro ⟨x,y⟩ hy
    obtain ⟨a,ha,h⟩ := mem_planeRow.mp hy
    exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨mem_univ _,ha⟩,Prod.ext rfl h.symm⟩
  exact (card_le_card cover).trans (card_image_le.trans (by simp))

/-- For a fixed point, count all vectors of vertical shifts that accept it. -/
theorem accepting_offsets {k : ℕ} (s : Finset K) (b : Word K k) :
    mean (fun a : Offsets K k ↦ by classical exact if accepts s b a then 1 else 0) ≤
      ((s.card : ℝ)/Fintype.card K)^k := by
  classical
  let opts (j : Fin k) := s.image (fun c ↦ (b j).2 - c*(b j).1^2)
  have eqs : (univ.filter fun a : Offsets K k ↦ accepts s b a) = Fintype.piFinset opts := by
    ext a
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,accepts,mem_planeRow,opts,mem_image]
    apply forall_congr'
    intro j
    apply exists_congr
    intro c
    constructor <;> rintro ⟨hc,h⟩ <;> exact ⟨hc,by linear_combination h⟩
  rw [mean_indicator,eqs,Fintype.card_piFinset]
  have hh : ∏ j, (opts j).card ≤ s.card^k := by
    calc
      _ ≤ ∏ _j : Fin k, s.card := Finset.prod_le_prod (fun _ _ ↦ card_image_le)
      _ = _ := by simp
  rw [div_pow]
  simp only [Offsets, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact_mod_cast hh

/-- A row contribution counts all old points with a fixed parent prefix. -/
def rowHits {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) (q : Word K l) (a : Offsets K k) : Finset (Word K d) := by
  classical
  exact (fiber (live s F l W) (fun z ↦ takeWord z (show l ≤ d by omega)) q).filter
    (fun z ↦ accepts s (blockWord h z) a)

theorem live_block_count {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) (f : Word K l → Offsets K k) :
    (live s (putBlock F f) (l+k) W).card = ∑ q, (rowHits h s F W q (f q)).card := by
  classical
  let pref (z : Word K d) := takeWord z (show l ≤ d by omega)
  rw [card_eq_sum_card_fiberwise (f := pref) (t := univ) (fun _ _ ↦ mem_univ _)]
  apply sum_congr rfl
  intro q _
  apply congrArg Finset.card
  ext z
  simp only [rowHits,fiber,mem_filter,mem_live,through_block h,pref]
  grind

theorem row_mean {d l k : ℕ} (h : l+k ≤ d) (s : Finset K) (F : Menu K d)
    (W : Finset (Word K d)) :
    (∑ q, mean (fun a ↦ ((rowHits h s F W q a).card : ℝ))) ≤
      (live s F l W).card * ((s.card : ℝ)/Fintype.card K)^k := by
  classical
  let pref (z : Word K d) := takeWord z (show l ≤ d by omega)
  let parents (q : Word K l) := fiber (live s F l W) pref q
  have per (q : Word K l) : mean (fun a ↦ ((rowHits h s F W q a).card : ℝ)) ≤
      (parents q).card * ((s.card : ℝ)/Fintype.card K)^k := by
    unfold rowHits
    simp_rw [natCast_card_filter, mean_sum]
    calc
      _ ≤ ∑ _z ∈ parents q, ((s.card : ℝ)/Fintype.card K)^k :=
        sum_le_sum fun z _ ↦ accepting_offsets s (blockWord h z)
      _ = _ := by simp
  apply (sum_le_sum (s := univ) fun q _ ↦ per q).trans
  rw [← Finset.sum_mul]
  have hh : ∑ q, (parents q).card = (live s F l W).card :=
    (card_eq_sum_card_fiberwise (fun a _ ↦ mem_univ (pref a))).symm
  rw [← Nat.cast_sum, hh]

#print axioms through_block
#print axioms accepting_offsets
#print axioms row_mean
end
end LogBound
