module

public import JetForms

@[expose] public section
open Finset Polynomial
noncomputable section
namespace ETJets

def bern (n : ℕ) : ℝ := (Nat.centralBinom n:ℝ)/4^n

lemma bern_choose (n : ℕ) : Ring.choose ((1/2:ℝ)+n-1) n = bern n := by
  rw [← Ring.multichoose_eq]
  induction n with
  | zero => norm_num [bern,Nat.centralBinom]
  | succ n ih =>
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:ℝ) (n+1)
    rw [ascPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_add,Polynomial.smeval_X,
      Polynomial.smeval_natCast,← Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at h
    simp only [nsmul_eq_mul,pow_zero,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
    have hc : ((n:ℝ)+1)*Nat.centralBinom (n+1)=2*(2*n+1)*(Nat.centralBinom n:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn : (n.factorial:ℝ)≠0 := by positivity
    rw [ih] at h
    unfold bern at *
    rw [eq_div_iff (by positivity),pow_succ]
    field_simp at h
    apply mul_left_cancel₀ (a:=((n:ℝ)+1)) (by positivity)
    nlinarith only [h,hc]

lemma bern_series {x : ℝ} (h : |x|<1) : HasSum (fun n ↦ bern n*x^n) (1/(1-x)^(1/2:ℝ)) := by
  have hm : x ∈ Metric.eball (0:ℝ) 1 := by simpa [Metric.mem_eball,edist_dist,Real.dist_eq, ← ENNReal.ofReal_one] using h
  have hh := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2:ℝ)).hasSum hm
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,zero_add,smul_eq_mul,bern_choose] at hh
  exact hh

lemma unit_pos : (0:ℝ)<(unitN:ℝ) := by norm_num [unitN]
lemma bern_ci {i : ℕ} (hi : i≤32) : bern i = (ci i:ℝ)/(unitN:ℝ) := by
  unfold bern ci unitN
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Nat.centralBinom]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hp : (4:ℝ)^(32-i)*4^i=4^32 := by rw [← pow_add,Nat.sub_add_cancel hi]
  nlinarith only [congrArg (fun x : ℝ ↦ 125*(Nat.choose (2*i) i:ℝ)*x) hp]

end ETJets
