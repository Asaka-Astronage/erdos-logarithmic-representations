module

public import Radial

@[expose] public section

open ET749 ETWave ETRadial ETMean Filter Finset Set
open scoped Topology
noncomputable section
namespace ETDensity

open Classical in
/-- Number of elements of E up to and including x. -/
def countTo (E : Set ℕ) (x : ℕ) := ((range (x+1)).filter (· ∈ E)).card

/-- Cut a normalized geometric average at x. The entire tail has weight at most q^x. -/
lemma abel_prefix (E : Set ℕ) (x : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    avg (ind E) q ≤ (1-q)*(∑ n ∈ range (x+1), ind E n * q^n) + q^x := by
  classical
  let f (n : ℕ) := ind E n * q^n
  have hf : Summable f := sum_mass (bdd_ind E) hq hq'
  have htail : ∑' n, f (n+(x+1)) ≤ (1-q)⁻¹ * q^(x+1) := by
    rw [← tsum_geometric_of_lt_one hq hq', ← tsum_mul_right]
    apply ((summable_nat_add_iff (x+1)).mpr hf).tsum_le_tsum _
      ((summable_geometric_of_lt_one hq hq').mul_right _)
    intro n
    dsimp [f]
    rw [pow_add]
    apply mul_le_of_le_one_left (by positivity)
    unfold ind
    split <;> norm_num
  unfold avg mass
  rw [← hf.sum_add_tsum_nat_add (x+1)]
  calc
    _ ≤ (1-q)*((∑ n ∈ range (x+1), f n)+(1-q)⁻¹*q^(x+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (by linarith)
    _ = (1-q)*(∑ n ∈ range (x+1), f n) + q^(x+1) := by field_simp
    _ ≤ _ := by rw [pow_succ]; gcongr; exact mul_le_of_le_one_right (by positivity) hq'.le

lemma abel_cut (E : Set ℕ) (x : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    avg (ind E) q ≤ (1-q)*countTo E x + q^x := by
  classical
  let f (n : ℕ) := ind E n * q^n
  have hhead : ∑ n ∈ range (x+1), f n ≤ (countTo E x : ℝ) := by
    rw [countTo,card_filter,Nat.cast_sum]
    apply sum_le_sum
    intro n _
    by_cases hn : n ∈ E <;> simp [f,ind,hn,pow_le_one₀ hq hq'.le]
  exact (abel_prefix E x hq hq').trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hhead (sub_nonneg.mpr hq'.le)) _)

/-- On the interval [log x - 2L, log x - L], a prefix of density at most
exp(-3L) contributes at most exp(-L), and the geometric tail at most exp(-exp L). -/
lemma abel_window (E : Set ℕ) {x : ℕ} (hx : 0 < (x:ℝ)) {L t : ℝ}
    (hc : (countTo E x : ℝ) ≤ Real.exp (-3*L)*x)
    (hl : Real.log x-2*L ≤ t) (hr : t ≤ Real.log x-L) :
    avg (ind E) (rad t^2) ≤ Real.exp (-L) + Real.exp (-Real.exp L) := by
  let q := rad t^2
  have hq : q<1 := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)
  have hrate : 1-q ≤ rate t := by
    dsimp [q]; rw [rad_sq]; linarith only [Real.add_one_le_exp (-rate t)]
  have heq : rate t * x = Real.exp (Real.log x-t) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hx,rate,mul_comm]
  have hhead : (1-q)*countTo E x ≤ Real.exp (-L) := by
    calc
      _ ≤ rate t * (Real.exp (-3*L)*x) :=
        mul_le_mul hrate hc (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (Real.log x-t-3*L) := by
        rw [show rate t * (Real.exp (-3*L)*x) = (rate t*x)*Real.exp (-3*L) by ring,
          heq,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have htail : q^x ≤ Real.exp (-Real.exp L) := by
    dsimp [q]; rw [rad_sq,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hh := Real.exp_le_exp.mpr (show L ≤ Real.log x-t by linarith)
    rw [← heq] at hh
    linarith
  exact (abel_cut E x (sq_nonneg _) hq).trans (add_le_add hhead htail)

def windowError (k : ℕ) := Real.exp (-spanT k) + Real.exp (-Real.exp (spanT k))

lemma windowError_lim : Tendsto windowError atTop (𝓝 0) := by
  unfold windowError
  simpa [Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp span_atTop).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp span_atTop))

/-- Select moving log-scale windows on which the Abel mass of E vanishes uniformly. -/
theorem sparse_windows (E : Set ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ x₀ : ℕ, ∃ x ≥ x₀, (countTo E x : ℝ) < δ*x) :
    ∃ w : Windows, ∀ k, ∀ t ∈ @cell w k,
      avg (ind E) (rad t^2) ≤ windowError k := by
  have pick (k : ℕ) : ∃ x : ℕ, Real.exp (3*spanT k) < x ∧
      (countTo E x : ℝ) ≤ Real.exp (-3*spanT k)*x := by
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (3*spanT k))
    obtain ⟨x,hx,hc⟩ := h _ (Real.exp_pos _) m
    exact ⟨x,hm.trans_le (Nat.cast_le.mpr hx),hc.le⟩
  choose x hx hc using pick
  have hpos k := (Real.exp_pos _).trans (hx k)
  let w : Windows := ⟨fun k ↦ Real.log (x k)-2*spanT k, fun k ↦ by
    have := (Real.lt_log_iff_exp_lt (hpos k)).mpr (hx k)
    linarith,spanT,fun _ ↦ le_rfl⟩
  refine ⟨w,fun k t ht ↦ abel_window E (hpos k) (hc k) ht.1 ?_⟩
  have hh := ht.2
  change t ≤ Real.log (x k)-2*spanT k+spanT k at hh
  linarith

end ETDensity
