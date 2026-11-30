module

public import Mathlib

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETMean

/-- Common lower bound for the left endpoint and the logarithmic length. -/
def spanT (k : ℕ) : ℝ := (k:ℝ)+1
lemma pos_span (k : ℕ) : 0 < spanT k := by unfold spanT; positivity
lemma span_atTop : Tendsto spanT atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))

/-- Both the left endpoints and the lengths of the moving windows escape to infinity. -/
class Windows where
  left : ℕ → ℝ
  lower : ∀ k, spanT k ≤ left k
  length : ℕ → ℝ
  long : ∀ k, spanT k ≤ length k

variable [Windows]
def lenT (k : ℕ) : ℝ := Windows.length k
lemma pos_len (k : ℕ) : 0 < lenT k := (pos_span k).trans_le (Windows.long k)
lemma len_atTop : Tendsto lenT atTop atTop := tendsto_atTop_mono Windows.long span_atTop
def botT (k : ℕ) : ℝ := Windows.left k
def topT (k : ℕ) : ℝ := botT k + lenT k
lemma width (k : ℕ) : topT k - botT k = lenT k := by simp [topT]
def cell (k : ℕ) := Icc (botT k) (topT k)
def ave (F : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ t in botT k..topT k, F k t)/lenT k

def UF := Ultrafilter.of (atTop : Filter ℕ)
def limU (f : ℕ → ℝ) : ℝ := limUnder (↑UF : Filter ℕ) f
def mean (F : ℕ → ℝ → ℝ) := limU (ave F)
def bounded (F : ℕ → ℝ → ℝ) := ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ t ∈ cell k, |F k t| ≤ B
def good (F : ℕ → ℝ → ℝ) := (∀ k, ContinuousOn (F k) (cell k)) ∧ bounded F

lemma pos_bot (k : ℕ) : 0 < botT k := (pos_span k).trans_le (Windows.lower k)
lemma endpoints (k : ℕ) : botT k ≤ topT k := by unfold topT; linarith [pos_len k]
lemma intg {F : ℕ → ℝ → ℝ} (hf : good F) (k : ℕ) :
    IntervalIntegrable (F k) volume (botT k) (topT k) :=
  (by simpa [cell,uIcc_of_le (endpoints k)] using hf.1 k : ContinuousOn (F k) (uIcc _ _)).intervalIntegrable

omit [Windows] in
lemma limU_spec {f : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ k in atTop, |f k| ≤ B) :
    Tendsto f (↑UF : Filter ℕ) (𝓝 (limU f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (UF.map f) (s := Icc (-B) B) (by
    change {k | f k ∈ Icc (-B) B} ∈ (↑UF : Filter ℕ)
    exact Ultrafilter.of_le atTop (h.mono fun _ hk ↦ abs_le.mp hk))
  exact ⟨x,hx⟩

lemma ave_bound {F : ℕ → ℝ → ℝ} (hf : good F) {B : ℝ} {k : ℕ}
    (h : ∀ t ∈ cell k, |F k t| ≤ B) : |ave F k| ≤ B := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=botT k) (b:=topT k) (f:=F k) (C:=B) (by
      intro t ht
      rw [uIoc_of_le (endpoints k)] at ht
      exact (Real.norm_eq_abs _).trans_le (h t (Ioc_subset_Icc_self ht)))
  rw [ave,abs_div,abs_of_pos (pos_len _)]
  apply (div_le_iff₀ (pos_len _)).mpr
  rw [Real.norm_eq_abs, width k, abs_of_pos (pos_len k)] at H
  linarith

lemma mean_spec {F : ℕ → ℝ → ℝ} (hf : good F) :
    Tendsto (ave F) (↑UF : Filter ℕ) (𝓝 (mean F)) := by
  obtain ⟨B,h⟩ := hf.2
  exact limU_spec (h.mono fun _ hk ↦ ave_bound hf hk)

lemma good_const (a : ℝ) : good (fun _ _ ↦ a) :=
  ⟨fun _ ↦ continuousOn_const, |a|, .of_forall fun _ _ _ ↦ le_rfl⟩

lemma good_add {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G) :
    good (fun k t ↦ F k t + G k t) := by
  obtain ⟨b,hb⟩ := hf.2; obtain ⟨c,hc⟩ := hg.2
  refine ⟨fun k ↦ (hf.1 k).add (hg.1 k),b+c,?_⟩
  filter_upwards [hb,hc] with k hk hl t ht
  exact (abs_add_le ..).trans (add_le_add (hk t ht) (hl t ht))

lemma good_mul {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G) :
    good (fun k t ↦ F k t * G k t) := by
  obtain ⟨b,hb⟩ := hf.2; obtain ⟨c,hc⟩ := hg.2
  refine ⟨fun k ↦ (hf.1 k).mul (hg.1 k),b*c,?_⟩
  filter_upwards [hb,hc] with k hk hl t ht
  rw [abs_mul]
  exact mul_le_mul (hk t ht) (hl t ht) (abs_nonneg _) ((abs_nonneg _).trans (hk t ht))

lemma mean_const (a : ℝ) : mean (fun _ _ ↦ a) = a := by
  apply tendsto_nhds_unique (mean_spec (good_const a))
  convert tendsto_const_nhds (f := (↑UF : Filter ℕ)) (x:=a) using 1
  funext k
  simp [ave,width,smul_eq_mul,(pos_len k).ne']

lemma mean_add {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G) :
    mean (fun k t ↦ F k t + G k t) = mean F+mean G := by
  apply tendsto_nhds_unique (mean_spec (good_add hf hg))
  convert (mean_spec hf).add (mean_spec hg) using 1
  funext k; simp [ave,intervalIntegral.integral_add (intg hf k) (intg hg k), add_div]

lemma mean_smul (a : ℝ) {F : ℕ → ℝ → ℝ} (hf : good F) :
    mean (fun k t ↦ a*F k t) = a*mean F := by
  apply tendsto_nhds_unique (mean_spec (good_mul (good_const a) hf))
  convert (mean_spec hf).const_mul a using 1
  funext k; simp [ave,intervalIntegral.integral_const_mul,mul_div_assoc]

lemma mean_mono {F G : ℕ → ℝ → ℝ} (hf : good F) (hg : good G)
    (h : ∀ᶠ k in atTop, ∀ t ∈ cell k, F k t ≤ G k t) : mean F ≤ mean G := by
  apply le_of_tendsto_of_tendsto (mean_spec hf) (mean_spec hg)
  apply Ultrafilter.of_le atTop
  filter_upwards [h] with k hk
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (endpoints k) (intg hf k) (intg hg k) hk) (pos_len k).le

end ETMean
