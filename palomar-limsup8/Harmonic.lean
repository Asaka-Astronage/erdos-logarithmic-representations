module

public import LogMass

@[expose] public section

open ET749 ETWave ETRadial ETMean Filter Finset Set MeasureTheory
open scoped Topology
noncomputable section
namespace ETDensity

/-- The reciprocal weights of the positive members of E up to x. -/
def harmonicMass (E : Set ℕ) (x : ℕ) : ℝ :=
  ∑ i ∈ range x, ind E (i+1) / ((i:ℝ)+1)

private def term (E : Set ℕ) (i : ℕ) (t : ℝ) :=
  ind E (i+1) * (rate t * Real.exp (-((i:ℝ)+1)*rate t))

private lemma cont_term (E : Set ℕ) (i : ℕ) : Continuous (term E i) := by
  unfold term rate; fun_prop

private lemma term_integral (E : Set ℕ) (i : ℕ) (a b : ℝ) :
    (∫ t in a..b, term E i t) ≤ ind E (i+1) / ((i:ℝ)+1) := by
  let n : ℝ := (i:ℝ)+1
  have hn : 0<n := by dsimp [n]; positivity
  let P (t : ℝ) := ind E (i+1)*Real.exp (-n*rate t)/n
  have hd (t : ℝ) : HasDerivAt P (term E i t) t := by
    have hs : HasDerivAt rate (-rate t) t := by
      unfold rate
      simpa using (hasDerivAt_id t).neg.exp
    have h := (((hs.const_mul (-n)).exp.const_mul (ind E (i+1))).div_const n)
    convert h using 1
    dsimp [term,n]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) ((cont_term E i).intervalIntegrable ..)]
  have hP : 0 ≤ P a := div_nonneg (mul_nonneg (ind_nonneg ..) (Real.exp_pos _).le) hn.le
  apply (sub_le_self _ hP).trans
  apply div_le_div_of_nonneg_right _ hn.le
  exact mul_le_of_le_one_right (ind_nonneg ..) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le))

private lemma mass_le_terms (E : Set ℕ) {x : ℕ} (hx : 0<(x:ℝ)) {L t : ℝ}
    (hl : L ≤ t) (hr : t ≤ Real.log x-L) :
    abelMass E t ≤ (∑ i ∈ range x, term E i t) + (Real.exp (-L)+Real.exp (-Real.exp L)) := by
  let q := rad t^2
  have hq : q<1 := pow_lt_one₀ (rad_pos t).le (rad_lt t) (by decide)
  have h₁ := abel_prefix E x (sq_nonneg (rad t)) hq
  have hrate : 1-q ≤ rate t := by
    dsimp [q]; rw [rad_sq]; linarith only [Real.add_one_le_exp (-rate t)]
  have ht : q^x ≤ Real.exp (-Real.exp L) := by
    dsimp [q]; rw [rad_sq,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hh := Real.exp_le_exp.mpr (show L ≤ Real.log x-t by linarith)
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hx] at hh
    dsimp [rate]; linarith
  have h₀ : rate t*ind E 0 ≤ Real.exp (-L) := by
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (by unfold ind; split <;> norm_num)).trans
    exact Real.exp_le_exp.mpr (by linarith)
  have hpre := mul_le_mul_of_nonneg_right hrate
    (sum_nonneg (s:=range (x+1)) (f:=fun n ↦ ind E n * q^n)
      fun n _ ↦ mul_nonneg (ind_nonneg ..) (pow_nonneg (sq_nonneg _) _))
  have eq (i : ℕ) : rate t * (ind E (i+1)*q^(i+1)) = term E i t := by
    dsimp [q,term]; rw [rad_sq,← Real.exp_natCast_mul]; push_cast
    rw [show ((i:ℝ)+1)*(-rate t) = -((i:ℝ)+1)*rate t by ring]; ring
  have hsum : rate t*(∑ n ∈ range (x+1), ind E n*q^n) =
      (∑ i ∈ range x, term E i t) + rate t*ind E 0 := by
    rw [Finset.sum_range_succ',pow_zero,mul_one,mul_add,Finset.mul_sum]
    simp_rw [eq]
  rw [hsum] at hpre
  change abelMass E t ≤ (1-q)*(∑ n ∈ range (x+1), ind E n*q^n)+q^x at h₁
  linarith only [h₁,hpre,ht,h₀]

set_option linter.concreteInstances false in
lemma ave_le_harmonic [Windows] (E : Set ℕ) (k : ℕ) {x : ℕ} (hx : 0<(x:ℝ))
    (hr : topT k ≤ Real.log x-spanT k) :
    ave (fun _ t ↦ abelMass E t) k ≤ harmonicMass E x / lenT k + windowError k := by
  let F (t : ℝ) := ∑ i ∈ range x, term E i t
  have hF : Continuous F := continuous_finsetSum _ (fun i _ ↦ cont_term E i)
  have hI := intervalIntegral.integral_mono_on (endpoints k)
    ((abel_regular E).1.intervalIntegrable (μ:=volume) (botT k) (topT k))
    ((hF.add (continuous_const (y := windowError k))).intervalIntegrable (μ:=volume) (botT k) (topT k))
    (fun t ht ↦ mass_le_terms E hx ((Windows.lower k).trans ht.1) (ht.2.trans hr))
  change (∫ t in botT k..topT k, abelMass E t) ≤ ∫ t in botT k..topT k, F t + windowError k at hI
  rw [intervalIntegral.integral_add (hF.intervalIntegrable ..) (intervalIntegrable_const),
    intervalIntegral.integral_const,width,smul_eq_mul] at hI
  have hh : (∫ t in botT k..topT k, F t) ≤ harmonicMass E x := by
    unfold F harmonicMass
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (cont_term E i).intervalIntegrable ..)]
    exact sum_le_sum fun i _ ↦ term_integral E i _ _
  unfold ave
  apply (div_le_iff₀ (pos_len k)).mpr
  rw [add_mul,div_mul_cancel₀ _ (pos_len k).ne']
  linarith

end ETDensity
