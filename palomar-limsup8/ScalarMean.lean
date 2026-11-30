module

public import LogShift

@[expose] public section
open Filter Set
open scoped Topology
set_option linter.concreteInstances false
noncomputable section
namespace ETMean

variable [ETMean.Windows]
def scalar (f : ℝ → ℝ) := mean (fun _ t ↦ f t)
def regular (f : ℝ → ℝ) := Continuous f ∧ ∃ B, ∀ᶠ t in atTop, |f t| ≤ B
lemma regular.good {f : ℝ → ℝ} (h : regular f) : good (fun _ t ↦ f t) := by
  obtain ⟨hc,B,hB⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hB
  exact good_tail hc ha
omit [Windows] in
section
lemma regular.of_limit {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (ht : Tendsto f atTop (𝓝 c)) :
    regular f := ⟨hc,|c|+1,((continuous_abs.continuousAt.tendsto.comp ht).eventually_lt_const
      (show |c| < |c|+1 by linarith)).mono fun _ h ↦ h.le⟩
lemma regular.const (c : ℝ) : regular (fun _ ↦ c) := ⟨continuous_const,|c|,.of_forall fun _ ↦ le_rfl⟩
lemma regular.mul {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) : regular (fun t ↦ f t*g t) := by
  obtain ⟨h₁,B,hB⟩ := hf; obtain ⟨h₂,D,hD⟩ := hg
  refine ⟨h₁.mul h₂,B*D,?_⟩
  filter_upwards [hB,hD] with t ht hs
  rw [abs_mul]; exact mul_le_mul ht hs (abs_nonneg _) ((abs_nonneg _).trans ht)
lemma regular.add {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) : regular (fun t ↦ f t+g t) := by
  obtain ⟨h₁,B,hB⟩ := hf; obtain ⟨h₂,D,hD⟩ := hg
  refine ⟨h₁.add h₂,B+D,?_⟩
  filter_upwards [hB,hD] with t ht hs
  exact (abs_add_le ..).trans (add_le_add ht hs)
lemma regular.sub {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) : regular (fun t ↦ f t-g t) := by
  simpa [sub_eq_add_neg] using hf.add ((regular.const (-1)).mul hg)
lemma regular.sq {f : ℝ → ℝ} (hf : regular f) : regular (fun t ↦ f t^2) := by simpa only [pow_two] using hf.mul hf

end

lemma scalar_const (c : ℝ) : scalar (fun _ ↦ c) = c := mean_const _
lemma scalar_add {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) :
    scalar (fun t ↦ f t+g t) = scalar f+scalar g := mean_add hf.good hg.good
lemma scalar_sub {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) :
    scalar (fun t ↦ f t-g t) = scalar f-scalar g := mean_sub hf.good hg.good
lemma scalar_mul (c : ℝ) {f : ℝ → ℝ} (hf : regular f) :
    scalar (fun t ↦ c*f t) = c*scalar f := mean_smul _ hf.good
lemma tail_mono {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) (h : ∀ᶠ t in atTop, f t≤g t) :
    scalar f ≤ scalar g := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  apply mean_mono hf.good hg.good
  filter_upwards [bot_atTop.eventually_ge_atTop a] with k hk t ht
  exact ha t (hk.trans ht.1)
lemma scalar_of_limit {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (ht : Tendsto f atTop (𝓝 c)) :
    scalar f=c := by
  have hf := regular.of_limit hc ht
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have h := tail_mono hf (regular.const (c+ε)) ((ht.eventually_lt_const (show c<c+ε by linarith)).mono fun _ h ↦ h.le)
    rwa [scalar_const] at h
  · apply le_of_forall_pos_le_add
    intro ε hε
    have h := tail_mono (regular.const (c-ε)) hf ((ht.eventually_const_lt (show c-ε<c by linarith)).mono fun _ h ↦ h.le)
    rw [scalar_const] at h; linarith

lemma scalar_upper_error {f g e : ℝ → ℝ} (hf : regular f) (hg : regular g) (he : Continuous e)
    (he' : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ t in atTop, f t ≤ g t+e t) : scalar f ≤ scalar g := by
  have hh := tail_mono hf (hg.add (regular.of_limit he he')) h
  rwa [scalar_add hg (regular.of_limit he he'),scalar_of_limit he he',add_zero] at hh

end ETMean
