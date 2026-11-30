module

public import BlockTables
public import GoodCoordinates

@[expose] public section

namespace LogBound
open Finset Real
noncomputable section

/-- The cardinality of the entire bad set is controlled by adding the per-target
counts, even though the targets use the same table. -/
theorem choose_block {p l k : ℕ} [Fact p.Prime] (h : l+k ≤ 16) (s : Finset (ZMod p))
    (F : Menu (ZMod p) 16) (W : Space p → Finset (Space p)) {b t z μ : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t)
    (cap : ∀ v q a, ((rowHits h s F (W v) q a).card : ℝ) ≤ b)
    (mass : ∀ v, (live s F l (W v)).card * ((s.card : ℝ)/p)^k ≤ μ)
    (budget : (p:ℝ)^32 * exp (((exp t-1)*μ-t*z)/b) < 1) :
    ∃ F' : Menu (ZMod p) 16, ∀ v, ((live s F' (l+k) (W v)).card : ℝ) < z := by
  classical
  let Y (v : Space p) (q : Word (ZMod p) l) (a : Offsets (ZMod p) k) : ℝ :=
    (rowHits h s F (W v) q a).card
  have meanCap (v : Space p) : ∑ q, mean (Y v q) ≤ μ := by
    apply (row_mean h s F (W v)).trans
    simpa using mass v
  obtain ⟨f,hf⟩ := choose_table (z := z) Y hb ht (fun _ _ _ ↦ Nat.cast_nonneg _) cap meanCap
    (by rw [show Fintype.card (Space p) = p^32 from word_card p 16, Nat.cast_pow]; exact budget)
  refine ⟨putBlock F f,fun v ↦ ?_⟩
  rw [live_block_count h, Nat.cast_sum]
  exact hf v

/-- Cancel the loss of k independent plane conditions against k powers of p. -/
theorem mass_bound {p l k j C : ℕ} [Fact p.Prime] {W : Finset (Space p)}
    {s : Finset (ZMod p)} (hs : RowBasis s) {F : Menu (ZMod p) 16}
    (h : (live s F l W).card ≤ C*p^(k+j)) :
    (live s F l W).card * ((s.card:ℝ)/p)^k ≤ (C:ℝ)*3^k*(p:ℝ)^j := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  calc
    _ ≤ ((C:ℝ)*p^(k+j)) * (3/(p:ℝ))^k := by
      gcongr
      · exact_mod_cast h
      · exact_mod_cast hs.small
    _ = _ := by rw [pow_add, div_pow]; field_simp

/-- p^32 times the early-layer error exp(-p) is strictly smaller than one. -/
theorem early_budget {p : ℕ} (hp : 4096 < p) : (p:ℝ)^32 * exp (-(p:ℝ)) < 1 := by
  have hp' : (4096:ℝ) < p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := by positivity
  have hroot := Real.sq_sqrt pp.le
  have hs : 64 < Real.sqrt (p:ℝ) := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  have hlog := Real.log_le_self (Real.sqrt_nonneg (p:ℝ))
  rw [Real.log_sqrt pp.le] at hlog
  have hl : 32*Real.log p < p := by nlinarith [mul_lt_mul_of_pos_right hs (by positivity : 0 < Real.sqrt (p:ℝ))]
  rw [← Real.exp_log (pow_pos pp 32), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  norm_num at *
  linarith

/-- Extend by k planes. The row cap has one power of p to spare relative to
the surviving mass at the next depth. -/
theorem advance {p l k e B C : ℕ} [Fact p.Prime] (h : l+k ≤ 16) (hp : 4096 < p) (hB : 0 < B)
    (s : Finset (ZMod p)) (hs : RowBasis s) (F : Menu (ZMod p) 16) (W : Space p → Finset (Space p))
    (old : ∀ v, (live s F l (W v)).card ≤ C*p^(k+(e+1)))
    (parents : ∀ v q, (fiber (W v) (fun z ↦ takeWord z (show l ≤ 16 by omega)) q).card ≤ B*p^e) :
    ∃ F' : Menu (ZMod p) 16, ∀ v,
      (live s F' (l+k) (W v)).card ≤ (2*C*3^k+B)*p^(e+1) := by
  classical
  let b : ℝ := (B:ℝ)*p^e
  let m : ℝ := (C:ℝ)*3^k*(p:ℝ)^(e+1)
  let z : ℝ := (2*(C:ℝ)*3^k+B)*(p:ℝ)^(e+1)
  have bp : 0 < b := by dsimp [b]; positivity
  have cap v q a : ((rowHits h s F (W v) q a).card : ℝ) ≤ b := by
    have sub : rowHits h s F (W v) q a ⊆
        fiber (W v) (fun z ↦ takeWord z (show l ≤ 16 by omega)) q := by
      intro x hx
      obtain ⟨hh,hq⟩ := mem_filter.mp (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨(mem_live.mp hh).1,hq⟩
    dsimp [b]
    exact_mod_cast (card_le_card sub).trans (parents v q)
  have budget : (p:ℝ)^32 * exp (((exp 1-1)*m-1*z)/b) < 1 := by
    apply lt_of_le_of_lt _ (early_budget hp)
    gcongr
    apply (div_le_iff₀ bp).mpr
    have hh := mul_le_mul_of_nonneg_right (show exp 1-1 ≤ 2 by linarith [exp_one_lt_three])
      (show 0 ≤ m by dsimp [m]; positivity)
    dsimp only [m,b,z] at *
    rw [pow_succ (p:ℝ) e] at *
    linarith only [hh]
  obtain ⟨F',hF'⟩ := choose_block h s F W bp (show (0:ℝ) ≤ 1 by norm_num) cap
    (fun v ↦ mass_bound hs (old v)) budget
  refine ⟨F', fun v ↦ ?_⟩
  have hh := (hF' v).le
  dsimp [z] at hh
  exact_mod_cast hh

#print axioms advance
end
end LogBound
