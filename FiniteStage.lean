module

public import ChooseBlocks
public import LiveGeometry

@[expose] public section

namespace LogBound
open Finset Real Filter
open scoped Pointwise
noncomputable section

/-- Constants at the five intermediate blocks, independent of p,D and the target. -/
def prefixConstant (B : ℕ) : ℕ :=
  let c4 := 81*B
  let c7 := 2*c4*3^3+B
  let c8 := 2*c7*3^1+B
  let c9 := 2*c8*3^1+B
  let c11 := 2*c9*3^2+B
  2*c11*3^2+B

theorem choose_prefix {p B : ℕ} [Fact p.Prime] (hp : 4096 < p) (hB : 0 < B)
    (s : Finset (ZMod p)) (hs : RowBasis s) {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G B) :
    ∃ F : Menu (ZMod p) 16, ∀ v, (live s F 13 (reflected D G v)).card ≤ prefixConstant B*p^3 := by
  let W := reflected D G
  have four v q : (fiber (W v) (fun z ↦ takeWord z (by decide : 4 ≤ 16)) q).card ≤ B*p^8 := by
    rw [show W v = reflected D G v from rfl,reflected_fiber]
    exact card_image_le.trans (good.four _)
  have middle i e (hi : i ≤ 16) (he : 1 ≤ e) (hex : 48 ≤ 4*i+3*e) v q :
      (fiber (W v) (fun z ↦ takeWord z hi) q).card ≤ B*p^e := by
    rw [show W v = reflected D G v from rfl,reflected_fiber]
    exact card_image_le.trans (good.middle i e hi he hex _)
  obtain ⟨F7,h7⟩ := advance (l := 4) (k := 3) (e := 8) (by decide) hp hB s hs
    (fun _ _ ↦ 0) W (first_four good s hs) four
  obtain ⟨F8,h8⟩ := advance (l := 7) (k := 1) (e := 7) (by decide) hp hB s hs F7 W h7
    (middle 7 7 (by decide) (by decide) (by decide))
  obtain ⟨F9,h9⟩ := advance (l := 8) (k := 1) (e := 6) (by decide) hp hB s hs F8 W h8
    (middle 8 6 (by decide) (by decide) (by decide))
  obtain ⟨F11,h11⟩ := advance (l := 9) (k := 2) (e := 4) (by decide) hp hB s hs F9 W h9
    (middle 9 4 (by decide) (by decide) (by decide))
  exact advance (l := 11) (k := 2) (e := 2) (by decide) hp hB s hs F11 W h11
    (middle 11 2 (by decide) (by decide) (by decide))

theorem terminal_cap {p B : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (hs : RowBasis s)
    {D : Finset (Space p)} {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G B)
    (F : Menu (ZMod p) 16) (v q a) :
    (rowHits (by decide : 13+3 ≤ 16) s F (reflected D G v) q a).card ≤ 6 := by
  classical
  let f (_ : Word (ZMod p) 13) := a
  apply paths_line s hs (putBlock F f)
  · obtain ⟨x,y,hh⟩ := reflected_line good v q
    refine ⟨x,y,fun z hz ↦ hh z ?_⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨(mem_live.mp h1).1,h2⟩
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    have old := (mem_live.mp (mem_filter.mp h1).1).2
    have hh := (through_block (by decide : 13+3 ≤ 16) s F f z).mpr ⟨old,h2⟩
    exact mem_filter.mpr ⟨mem_univ _,fun i ↦ hh i i.isLt⟩

def finiteConstant (A : ℕ) : ℝ := (prefixConstant (40*A) : ℝ)*27+204

theorem choose_full {p A : ℕ} [Fact p.Prime] (hp : 4096 < p) (hA : 0 < A)
    (s : Finset (ZMod p)) (hs : RowBasis s) {D : Finset (Space p)}
    {G : Space p ≃ₗ[ZMod p] Space p} (good : GoodCoordinates D G (40*A)) :
    ∃ F : Menu (ZMod p) 16, ∀ v, ((live s F 16 (reflected D G v)).card : ℝ) ≤
        finiteConstant A * log p / log (log p) := by
  obtain ⟨F,hF⟩ := choose_prefix hp (by positivity) s hs good
  let μ : ℝ := (prefixConstant (40*A):ℝ)*27
  let t := log (log (p:ℝ))
  let z := finiteConstant A * log p / t
  have pp : 0 < (p:ℝ) := by positivity
  have hl : 1 < log (p:ℝ) := (Real.lt_log_iff_exp_lt pp).mpr
    (exp_one_lt_three.trans (by exact_mod_cast (show 3 < p by omega)))
  have ht : 0 < t := Real.log_pos hl
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have budget : (p:ℝ)^32 * exp (((exp t-1)*μ-t*z)/6) < 1 := by
    rw [show exp t = log (p:ℝ) from exp_log (by linarith)]
    have hz : t*z = (μ+204)*log p := by
      change t*(finiteConstant A * log p / t) = finiteConstant A * log p
      field_simp [ht.ne']
    rw [hz, ← exp_log (pow_pos pp 32), ← exp_add, exp_lt_one_iff, log_pow]
    norm_num
    nlinarith
  have mass v : (live s F 13 (reflected D G v)).card * ((s.card:ℝ)/p)^3 ≤ μ := by
    have hh := mass_bound (k := 3) (j := 0) hs (hF v)
    norm_num [μ] at hh ⊢
    exact hh
  obtain ⟨H,hH⟩ := choose_block (by decide : 13+3 ≤ 16) s F (reflected D G)
    (by norm_num : (0:ℝ) < 6) ht.le
    (fun v q a ↦ by exact_mod_cast terminal_cap s hs good F v q a) mass budget
  exact ⟨H,fun v ↦ (hH v).le⟩

/-- Pull a triangular basis back to the original coordinates. -/
def pullback {p : ℕ} [Fact p.Prime] (G : Space p ≃ₗ[ZMod p] Space p) (T : Finset (Space p)) :=
  T.map G.symm.toEmbedding

@[simp] theorem mem_pullback {p : ℕ} [Fact p.Prime] {G : Space p ≃ₗ[ZMod p] Space p}
    {T : Finset (Space p)} {a : Space p} : a ∈ pullback G T ↔ G a ∈ T := by
  simp [pullback]

theorem pullback_reps {p : ℕ} [Fact p.Prime] (G : Space p ≃ₗ[ZMod p] Space p)
    (T : Finset (Space p)) (v : Space p) : reps (pullback G T) (pullback G T) v = reps T T (G v) := by
  change (summands _ _ _).card = _
  have h : (summands (pullback G T) (pullback G T) v).map G.toEmbedding = summands T T (G v) := by
    ext z
    simp [map_sub]
  rw [← card_map G.toEmbedding, h]
  rfl

theorem mixed_count {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (F : Menu (ZMod p) 16)
    (G : Space p ≃ₗ[ZMod p] Space p) (D : Finset (Space p)) (v : Space p) :
    reps D (pullback G (paths s F)) v = (live s F 16 (reflected D G v)).card := by
  classical
  let f (a : Space p) := G (v-a)
  have inj : Function.Injective f := fun _ _ h ↦ sub_right_inj.mp (G.injective h)
  have eqs : (summands D (pullback G (paths s F)) v).image f = live s F 16 (reflected D G v) := by
    ext z
    simp only [mem_image,mem_summands,mem_pullback,mem_live,reflected,through,paths,mem_filter,
      mem_univ,true_and]
    constructor
    · rintro ⟨a,⟨ha,hh⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,fun i _ ↦ hh i⟩
    · rintro ⟨⟨a,ha,rfl⟩,hh⟩
      exact ⟨a,⟨ha,fun i ↦ hh i i.isLt⟩,rfl⟩
  rw [← eqs, card_image_of_injective _ inj]
  rfl

abbrev PairChoice (p : ℕ) [Fact p.Prime] :=
  (Space p ≃ₗ[ZMod p] Space p) × Menu (ZMod p) 16

def allPairs (p : ℕ) [Fact p.Prime] : Finset (PairChoice p) := by
  classical
  let : Fintype (Space p ≃ₗ[ZMod p] Space p) := Fintype.ofInjective
    (fun g : Space p ≃ₗ[ZMod p] Space p ↦ (g : Space p → Space p)) DFunLike.coe_injective
  exact univ

def goodPair {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (D : Finset (Space p))
    (z : ℝ) (gf : PairChoice p) : Prop :=
  let U := pullback gf.1 (paths s gf.2)
  ∀ v, 1 ≤ reps U U v ∧ reps U U v ≤ 18^16 ∧ (reps D U v : ℝ) ≤ z

def badPairs {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (D : Finset (Space p))
    (z : ℝ) : Finset (PairChoice p) := by
  classical
  exact (allPairs p).filter fun gf ↦ ¬goodPair s D z gf

/-- Strict cardinal inequality in the space GL × {all vertical-shift tables}. -/
theorem bad_pair_count (p A : ℕ) [Fact p.Prime] (hp : 4096 < p) (hpa : 40*A+38 < p)
    (hA : 0 < A) (D : Finset (Space p)) (hD : D.card ≤ A*p^16) :
    ∃ s : Finset (ZMod p), RowBasis s ∧
      (badPairs s D (finiteConstant A * log p / log (log p))).card < (allPairs p).card := by
  classical
  obtain ⟨G,good⟩ := good_coordinates p A hpa hA D hD
  obtain ⟨s,hs⟩ := three_parabolas p (by omega)
  obtain ⟨F,hF⟩ := choose_full hp hA s hs good
  refine ⟨s,hs,card_lt_card (filter_ssubset.mpr ⟨(G,F),by simp [allPairs],?_⟩)⟩
  apply not_not_intro
  intro v
  dsimp only
  rw [pullback_reps,mixed_count]
  obtain ⟨lo,hi⟩ := triangular_reps hs 16 F F (G v)
  exact ⟨lo,hi,hF v⟩

/-- Finite stage of Theorem L. The constants and prime threshold are uniform in D. -/
theorem finite_stage (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    ∀ [_hp : Fact p.Prime] (D : Finset (Space p)), (D.card : ℝ) ≤ C₀*(p:ℝ)^16 →
      ∃ U : Finset (Space p), U+U = univ ∧ ∀ v : Space p,
        1 ≤ reps U U v ∧ reps U U v ≤ 18^16 ∧
        (reps D U v : ℝ) ≤ C * log p / log (log p) := by
  let A := ⌈C₀⌉₊+1
  have hA : 0 < A := Nat.succ_pos _
  refine ⟨finiteConstant A, by dsimp [finiteConstant]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4097 (40*A+39))] with p hp
  intro _ D hd
  have hp1 : 4096 < p := by omega
  have hp2 : 40*A+38 < p := by omega
  have hca : C₀ ≤ (A:ℝ) := (Nat.le_ceil C₀).trans (by dsimp [A]; push_cast; linarith)
  have hD : D.card ≤ A*p^16 := by exact_mod_cast hd.trans (mul_le_mul_of_nonneg_right hca (by positivity : 0 ≤ (p:ℝ)^16))
  classical
  obtain ⟨s,_,hc⟩ := bad_pair_count p A hp1 hp2 hA D hD
  obtain ⟨gf,hmem,hg⟩ := exists_mem_notMem_of_card_lt_card hc
  have h : goodPair s D (finiteConstant A * log p / log (log p)) gf := by
    exact Classical.byContradiction (fun hn ↦ hg (mem_filter.mpr ⟨hmem,hn⟩))
  let U := pullback gf.1 (paths s gf.2)
  refine ⟨U,eq_univ_of_forall (fun v ↦ ?_),h⟩
  obtain ⟨a,ha⟩ := card_pos.mp (h v).1
  obtain ⟨ha,hb⟩ := mem_summands.mp ha
  exact mem_add.mpr ⟨a,ha,v-a,hb,by abel⟩

#print axioms bad_pair_count
#print axioms choose_prefix
#print axioms choose_full
#print axioms finite_stage
end
end LogBound
