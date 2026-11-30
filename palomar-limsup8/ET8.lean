module

public import ChooseMask
public import DiskProfile
public import NoDiscLaw

@[expose] public section

open ET749 ETWave ETRadial ETEval ETFilter ETMean ETCircle ETDisc ETProfile ETCap ETDiskProfile ETNoLaw ETJetProfile
open Filter Set
open scoped Topology Pointwise
noncomputable section
namespace ET8

set_option linter.concreteInstances false in
theorem profile_contradiction [Windows] (A : Set ℕ) {K : ℝ} (hK : ∀ n, (r A n:ℝ) ≤ K)
    (H : ℕ) (hu : 0 < scalar (weightedEnergy A (mask H) 1))
    (hgap : scalar (weightedEnergy A (mask H) 2) <
      (134:ℝ)/125*(scalar (weightedEnergy A (mask H) 1))^2) : False := by
  let W := mask H
  let S := state W (mask_range H)
  let G := basisFamily A
  let u := scalar (weightedEnergy A W 1)
  let q := scalar (weightedEnergy A W 2)
  have hX : regular (weightedEnergy A 1 1) := by
    rw [funext (unfiltered_X A)]
    exact regular_X A hK
  have hV : regular (weightedEnergy A 1 2) := by
    rw [funext (unfiltered_V A hK)]
    exact regular_V A hK
  apply no_disc_profile G S u q hu hgap
  · intro x hx hx'
    have hr := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using hx')
    have h := profile_limit A W 1 (regular_mask_X A H hK) hX (Real.sqrt_nonneg x) hr
    rw [circ_at G hx.le hx']
    change Tendsto (fun k ↦ eval W k (G.meanPower _ _ _ 1)) _ _
    convert h using 2
    rw [Real.sq_sqrt hx.le,pow_one,Real.sqrt_eq_rpow]
    dsimp only [u]
    ring
  · intro x hx hx'
    have hr := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using hx')
    have h := profile_limit A W 2 (regular_mask_Q A H hK) hV (Real.sqrt_nonneg x) hr
    rw [circ_at G hx.le hx']
    change Tendsto (fun k ↦ eval W k (G.meanPower _ _ _ 2)) _ _
    convert h using 2
    rw [Real.sq_sqrt hx.le,inv_pow,Real.sq_sqrt (sub_pos.mpr hx').le]
    dsimp only [q]
    ring

theorem tail_contradiction (A : Set ℕ) {N : ℕ} (hA : ∀ n≥N, n∈A+A) (h7 : ∀ n≥N, r A n≤7) : False := by
  letI : Windows := ⟨spanT,fun _ ↦ le_rfl,spanT,fun _ ↦ le_rfl⟩
  obtain ⟨H,_,hu,hgap⟩ := choose_mask A hA h7
  obtain ⟨K,_,hK⟩ := bdd_r_of_tail h7
  exact profile_contradiction A hK H hu hgap

/-- Every asymptotic basis of order two has at least eight ordered representations
for arbitrarily large integers. An equal-summand pair is counted once. -/
theorem infinitely_often_eight (A : Set ℕ) (hA : ∀ᶠ n in atTop, n∈A+A) :
    ∃ᶠ n in atTop, 8≤r A n := by
  by_contra h
  have hboth := hA.and (not_frequently.mp h)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hboth
  exact tail_contradiction A (fun n hn ↦ (hN n hn).1) (fun n hn ↦ by have := (hN n hn).2; omega)

theorem infinitely_often_seven (A : Set ℕ) (hA : ∀ᶠ n in atTop, n∈A+A) :
    ∃ᶠ n in atTop, 7≤r A n := (infinitely_often_eight A hA).mono fun n hn ↦ by omega

/-- The same statement with the witnesses for the asymptotic basis property
and the quantifiers for arbitrarily large integers written out. -/
theorem arbitrarily_large_eight_core (A : Set ℕ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ∀ N : ℕ, ∃ n ≥ N, 8 ≤ ET749.r A n := by
  obtain ⟨N,hN⟩ := hA
  apply frequently_atTop.mp (infinitely_often_eight A _)
  exact eventually_atTop.mpr ⟨N,hN⟩

#print ET749.r
#check arbitrarily_large_eight_core
#print axioms infinitely_often_eight
#print axioms infinitely_often_seven
#print axioms arbitrarily_large_eight_core
end ET8
