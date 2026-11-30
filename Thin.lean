module

public import TheoremL

@[expose] public section
/-! 主任（Claude, 2026-11-29 22:4x JST）: 定理 L の集合は「薄い基底」（|S ∩ [0,n]| ≤ c√n）でもある。
Erdős, Ann. NY Acad. Sci. 555 (1989) p.182 の (10)「薄い基底なら limsup f(n)/log n = ∞」の否定。 -/
namespace LogBound
open Finset Filter Real
open scoped Pointwise
noncomputable section

/-- |S ∩ [0,n]| -/
def countUpTo (S : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((range (n+1)).filter (fun a ↦ a ∈ S)).card

variable {p : ℕ → ℕ} {T : ℕ → Finset ℕ} {C : ℝ}

theorem past_card (seq : Sequence p T C) (k : ℕ) :
    (past T (k+1)).card ≤ 2*stageSize*(p k)^16 := by
  induction k with
  | zero =>
    have h : past T 1 = T 0 := by simp [past]
    rw [h]
    have h0 := (seq.stage 0).size
    have : stageSize*(p 0)^16 ≤ 2*stageSize*(p 0)^16 := by rw [mul_assoc 2]; omega
    exact h0.trans this
  | succ k ih =>
    have hpast : past T (k+1+1) = past T (k+1) ∪ T (k+1) := by
      simp only [past]; rw [Finset.range_add_one, Finset.biUnion_insert, union_comm]
    rw [hpast]
    have h1 := card_union_le (past T (k+1)) (T (k+1))
    have h2 := (seq.stage (k+1)).size
    have hr := (seq.ratio k).1
    have h3 : 2*(p k)^16 ≤ (p (k+1))^16 := by
      calc 2*(p k)^16 ≤ 2^16*(p k)^16 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2*p k)^16 := by rw [mul_pow]
        _ ≤ _ := Nat.pow_le_pow_left hr 16
    have h4 := Nat.mul_le_mul_left stageSize h3
    calc (past T (k+1) ∪ T (k+1)).card ≤ (past T (k+1)).card + (T (k+1)).card := h1
      _ ≤ 2*stageSize*(p k)^16 + stageSize*(p (k+1))^16 := Nat.add_le_add ih h2
      _ = stageSize*(2*(p k)^16) + stageSize*(p (k+1))^16 := by ring
      _ ≤ stageSize*(p (k+1))^16 + stageSize*(p (k+1))^16 := Nat.add_le_add_right h4 _
      _ = 2*stageSize*(p (k+1))^16 := by ring

theorem thin (seq : Sequence p T C) (n : ℕ) :
    (countUpTo (unionStages T) n : ℝ) ≤ (2*stageSize:ℝ) * Real.sqrt n := by
  classical
  have hmono : Monotone (scale p) := (scale_strict seq).monotone
  have hex : ∃ k, n < scale p k := ⟨n+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((scale_strict seq).id_le (n+1))⟩
  -- 要素 a ∈ T j は scale p j ≤ a
  have hloc : ∀ j a, a ∈ T j → scale p j ≤ a := fun j a ha ↦ ((seq.stage j).loc a ha).1
  have hsub : ∀ K, (∀ j, K ≤ j → n < scale p j) →
      (range (n+1)).filter (fun a ↦ a ∈ unionStages T) ⊆ past T K := by
    intro K hK a ha
    simp only [mem_filter, mem_range] at ha
    obtain ⟨hn, j, hj⟩ := ha
    have : j < K := by
      by_contra h
      have := hloc j a hj
      have := hK j (not_lt.1 h)
      omega
    simp only [past, mem_biUnion, mem_range]
    exact ⟨j, this, hj⟩
  set K := Nat.find hex with hKdef
  have hKspec : n < scale p K := Nat.find_spec hex
  have hall : ∀ j, K ≤ j → n < scale p j := fun j hj ↦ lt_of_lt_of_le hKspec (hmono hj)
  have hc := card_le_card (hsub K hall)
  unfold countUpTo
  rcases Nat.eq_zero_or_eq_succ_pred K with h0 | hs
  · have : past T K = ∅ := by rw [h0]; simp [past]
    rw [this] at hc
    simp only [card_empty, nonpos_iff_eq_zero] at hc
    have : ((range (n+1)).filter (fun a ↦ a ∈ unionStages T)).card = 0 := hc
    simp only [this, Nat.cast_zero]
    positivity
  · set K0 := K.pred
    have hK0 : ¬ n < scale p K0 := Nat.find_min hex (by omega)
    have hle : (p K0)^32 ≤ n := by unfold scale at hK0; omega
    rw [hs] at hc
    have hc2 := hc.trans (past_card seq K0)
    have hsq : ((p K0 : ℝ))^16 ≤ Real.sqrt n := by
      have e : ((p K0 : ℝ))^16 = Real.sqrt (((p K0 : ℝ))^32) := by
        rw [show (32:ℕ) = 16*2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
      rw [e]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
    calc (((range (n+1)).filter (fun a ↦ a ∈ unionStages T)).card : ℝ)
        ≤ ((2*stageSize*(p K0)^16 : ℕ) : ℝ) := by exact_mod_cast hc2
      _ = (2*stageSize:ℝ) * ((p K0 : ℝ))^16 := by push_cast; ring
      _ ≤ (2*stageSize:ℝ) * Real.sqrt n := by gcongr

/-- 定理 L の薄い版: 同じ集合が薄い基底。 -/
theorem theorem_L_thin : ∃ S : Set ℕ, 0 ∉ S ∧ (∀ᶠ n in atTop, n ∈ S + S) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (countUpTo S n : ℝ) ≤ c * Real.sqrt n) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (r S n : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := by
  obtain ⟨C,p,T,hC,seq⟩ := exists_sequence
  have hpos : (0:ℝ) < 2*stageSize := by
    have : 0 < stageSize := by unfold stageSize height carrySize; positivity
    have : (0:ℝ) < stageSize := by exact_mod_cast this
    linarith
  refine ⟨unionStages T,?_,?_,⟨2*stageSize, hpos, thin seq⟩,totalConstant C,?_,?_⟩
  · rintro ⟨k,hk⟩
    exact (scale_pos seq k).not_ge ((seq.stage k).loc _ hk).1
  · filter_upwards [eventually_ge_atTop (3*scale p 0)] with n hn
    exact union_covers seq n hn
  · have hr : 0 < radius := by decide
    have hs : 0 < sameBound := by decide
    unfold totalConstant
    positivity
  · filter_upwards [eventually_ge_atTop 64] with n hn
    simpa only [growth, mul_div_assoc] using union_reps seq hC n hn

#print axioms theorem_L_thin
end
end LogBound
