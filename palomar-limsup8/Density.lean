module

public import ET8
public import DensityLevel

@[expose] public section

open ET749 ETMean ETCap ETDensity
open scoped Pointwise
noncomputable section
namespace ET8

open Classical in
/-- For an asymptotic basis with bounded ordered representation function, the integers
with at least eight ordered representations have positive lower natural density. -/
theorem positive_lower_density_eight_core (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    (hbounded : ∃ K : ℕ, ∀ n, ET749.r A n ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ*(x:ℝ) ≤ (((Finset.range (x+1)).filter (fun n ↦ 8 ≤ ET749.r A n)).card : ℝ) := by
  obtain ⟨N,hN⟩ := hA
  obtain ⟨B,hB⟩ := hbounded
  have hK : ∀ n, (r A n:ℝ) ≤ max 8 (B:ℝ) := fun n ↦
    (Nat.cast_le.mpr (hB n)).trans (le_max_right ..)
  by_contra! h
  obtain ⟨w,hw⟩ := sparse_windows (exceptional A) (by
    intro δ hδ x₀
    obtain ⟨x,hx,hcx⟩ := h δ hδ x₀
    refine ⟨x,hx,?_⟩
    have heq : countTo (exceptional A) x =
        ((Finset.range (x+1)).filter (fun n ↦ 8 ≤ r A n)).card := by
      unfold countTo
      exact congrArg Finset.card (Finset.filter_congr (fun _ _ ↦ Iff.rfl))
    rwa [heq])
  let : Windows := w
  have hA' : ∀ n ≥ N, n ∈ A+A := hN
  have hlevel := level_mean_sparse A hA' (le_max_left ..) hK hw
  obtain ⟨H,_,hu,hgap⟩ := choose_mask_of_level A hA' hK hlevel
  exact profile_contradiction A hK H hu hgap

#check positive_lower_density_eight_core
#print axioms positive_lower_density_eight_core

end ET8
