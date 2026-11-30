module

public import TableCount

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem mean_sum {I : Type*} (s : Finset I) (f : I → Ω → ℝ) :
    mean (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  rw [mean, Finset.sum_comm, Finset.sum_div]
  rfl

@[simp] theorem mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω ↦ c) = c := by
  simp [mean, ne_of_gt (Fintype.card_pos (α := Ω))]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g := by
  unfold mean
  gcongr with ω
  exact h ω

theorem mean_sub (f g : Ω → ℝ) : mean (fun ω ↦ f ω - g ω) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_div (f : Ω → ℝ) (c : ℝ) : mean (fun ω ↦ f ω / c) = mean f / c := by
  simp only [mean, ← Finset.sum_div]
  ring

theorem mean_indicator (P : Ω → Prop) [DecidablePred P] :
    mean (fun ω ↦ if P ω then 1 else 0) = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [mean]

/-- Simultaneous choices by adding the normalized counts. -/
theorem simultaneous_means [Nonempty Ω] {I : Type*} [Fintype I]
    (f : I → Ω → ℝ) (c : I → ℝ) (pos : ∀ i, 0 < c i)
    (nn : ∀ i ω, 0 ≤ f i ω) (bound : ∀ i, mean (f i) ≤ c i) :
    ∃ ω, ∀ i, f i ω ≤ Fintype.card I * c i := by
  classical
  let total (ω : Ω) := ∑ i, f i ω / c i
  have h : mean total ≤ Fintype.card I := calc
    _ = ∑ i, mean (f i) / c i := by simp only [total, mean_sum, mean_div]
    _ ≤ ∑ _i : I, (1 : ℝ) :=
      sum_le_sum fun i _ ↦ (div_le_one (pos i)).mpr (bound i)
    _ = _ := by simp
  have hex : ∃ ω, total ω ≤ Fintype.card I := by
    by_contra! hbad
    have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset Ω)) univ_nonempty (fun ω _ ↦ hbad ω)
    change (∑ ω, total ω) / _ ≤ _ at h
    rw [div_le_iff₀ (by positivity)] at h
    simp only [sum_const, card_univ, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨ω,hω⟩ := hex
  exact ⟨ω,fun i ↦ (div_le_iff₀ (pos i)).mp <|
    (single_le_sum (f := fun j ↦ f j ω / c j)
      (fun j _ ↦ div_nonneg (nn j ω) (pos j).le) (mem_univ i)).trans hω⟩

end
end LogBound
