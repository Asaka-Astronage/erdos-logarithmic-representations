module

public import Harmonic

@[expose] public section

open ET749 ETMean ETJets ETDensity Filter Finset Set
open scoped Topology Pointwise
noncomputable section
namespace ETDensity

def logRatio (E : Set ℕ) (x : ℕ) := harmonicMass E x / Real.log x

lemma logRatio_nonneg (E : Set ℕ) (x : ℕ) : 0 ≤ logRatio E x :=
  div_nonneg (sum_nonneg fun i _ ↦ div_nonneg (ind_nonneg ..) (by positivity))
    (Real.log_natCast_nonneg x)

lemma logRatio_eventually_le (E : Set ℕ) : ∀ᶠ x : ℕ in atTop, logRatio E x ≤ 2 := by
  have hh (x : ℕ) : harmonicMass E x ≤ (harmonic x : ℝ) := by
    unfold harmonicMass harmonic
    push_cast
    apply sum_le_sum
    intro i _
    rw [div_eq_mul_inv]
    apply mul_le_of_le_one_left (by positivity)
    unfold ind; split <;> norm_num
  have hl : Tendsto (fun x : ℕ ↦ Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 1] with x hx
  apply (div_le_iff₀ (by linarith : 0<Real.log x)).mpr
  linarith only [hh x,harmonic_le_one_add_log x,hx]

/-- Any cofinal sequence of low harmonic ratios gives windows with a mean
Abel mass at most the same bound. Their length is log x minus two margins k+1. -/
lemma windows_of_low_logRatio (E : Set ℕ) {d : ℝ}
    (h : ∃ᶠ x in atTop, logRatio E x ≤ d) :
    ∃ w : Windows, @scalar w (abelMass E) ≤ d := by
  obtain ⟨x₁,hx₁⟩ := h.exists
  have hd : 0≤d := (logRatio_nonneg E x₁).trans hx₁
  have pick (k : ℕ) : ∃ x : ℕ, Real.exp (spanT k^2+2*spanT k) < x ∧ logRatio E x ≤ d := by
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (spanT k^2+2*spanT k))
    obtain ⟨x,hx,h'⟩ := frequently_atTop.mp h m
    exact ⟨x,hm.trans_le (Nat.cast_le.mpr hx),h'⟩
  choose x hx hr using pick
  have hpos k := (Real.exp_pos _).trans (hx k)
  have hlog k := (Real.lt_log_iff_exp_lt (hpos k)).mpr (hx k)
  let w : Windows := ⟨spanT,fun _ ↦ le_rfl, fun k ↦ Real.log (x k)-2*spanT k, fun k ↦ by
    have hL : 1 ≤ spanT k := by unfold spanT; linarith [Nat.cast_nonneg (α:=ℝ) k]
    nlinarith [hlog k,sq_nonneg (spanT k-1)]⟩
  let : Windows := w
  refine ⟨w,?_⟩
  have hlen (k : ℕ) : lenT k = Real.log (x k)-2*spanT k := rfl
  have hterm (k : ℕ) : harmonicMass E (x k)/lenT k ≤ d + 2*d/spanT k := by
    have hL := pos_span k
    have hp : 0<Real.log (x k) := by nlinarith [hlog k,sq_nonneg (spanT k)]
    have hh := (div_le_iff₀ hp).mp (hr k)
    have hh' : spanT k^2 ≤ lenT k := by rw [hlen]; linarith [hlog k]
    have hm := mul_le_mul_of_nonneg_left hh' (show 0≤2*d/spanT k by positivity)
    have heq : 2*d/spanT k * spanT k^2 = 2*d*spanT k := by field_simp
    rw [heq] at hm
    apply (div_le_iff₀ (pos_len k)).mpr
    have he : d * Real.log (x k) = d*lenT k + 2*d*spanT k := by rw [hlen]; ring
    linarith
  have hz : Tendsto (fun k ↦ d + 2*d/spanT k + windowError k) atTop (𝓝 d) := by
    have ht : Tendsto (fun k ↦ 2*d/spanT k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop span_atTop
    simpa using ((tendsto_const_nhds (x:=d)).add ht).add windowError_lim
  apply le_of_tendsto_of_tendsto' (mean_spec (abel_regular E).good) (hz.mono_left (Ultrafilter.of_le atTop))
  intro k
  have ht : topT k ≤ Real.log (x k)-spanT k := by
    change spanT k+(Real.log (x k)-2*spanT k) ≤ _
    linarith
  exact (ave_le_harmonic E k (hpos k) ht).trans (add_le_add_left (hterm k) _)

end ETDensity
namespace ET8

/-- Explicit lower logarithmic density bound (9), for ordered representations. -/
theorem lower_log_density_eight_core (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (ET749.r A n : ℝ) ≤ K) :
    2*((134:ℝ)/125-(8-4*Real.sqrt 3))/((K-2)*(K-6)) ≤
      liminf (logRatio (exceptional A)) atTop := by
  obtain ⟨N,hN⟩ := hA
  have hA' : ∀ n ≥ N, n ∈ A+A := hN
  let E := exceptional A
  have hb : atTop.IsBoundedUnder (· ≤ ·) (logRatio E) := ⟨2,logRatio_eventually_le E⟩
  have hl : atTop.IsBoundedUnder (· ≥ ·) (logRatio E) := ⟨0,show ∀ᶠ x : ℕ in atTop, 0 ≤ logRatio E x from .of_forall (logRatio_nonneg E)⟩
  apply (le_liminf_iff hb.isCoboundedUnder_ge hl).mpr
  intro d hd
  by_contra hf
  have h : ∃ᶠ x in atTop, logRatio E x ≤ d := by
    change ¬∀ᶠ x : ℕ in atTop, ¬logRatio E x ≤ d
    simpa only [not_le] using hf
  obtain ⟨w,hw⟩ := windows_of_low_logRatio E h
  let : Windows := w
  exact (not_le.mpr hd) ((mean_abel_lower A hA' hK₀ hK).trans hw)

/-- A rational lower estimate for (9), in particular greater than 1/30000 at K = 8. -/
theorem lower_log_density_eight_gt (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    {K : ℝ} (hK₀ : 8 ≤ K) (hK : ∀ n, (ET749.r A n : ℝ) ≤ K) :
    1/(2500*((K-2)*(K-6))) < liminf (logRatio (exceptional A)) atTop := by
  apply lt_of_lt_of_le _ (lower_log_density_eight_core A hA hK₀ hK)
  have hD : 0 < (K-2)*(K-6) := mul_pos (by linarith) (by linarith)
  rw [← div_div]
  apply (div_lt_div_iff_of_pos_right hD).mpr
  have hs : (34641:ℝ)/20000 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

#check lower_log_density_eight_core
#print axioms lower_log_density_eight_core
#print axioms lower_log_density_eight_gt

end ET8
