module

public import OrderedPairs
public import EnergySeries
public import CircleState

@[expose] public section
open ETJets ETEnergy ETDisc ET749 ETHardy Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace ETTrace

variable {Ω : Type*} [TopologicalSpace Ω]
def radius : ℝ := Real.sqrt rho
lemma radius_pos : 0<radius := Real.sqrt_pos.mpr rho_pos
lemma radius_lt : radius<1 := by rw [radius,Real.sqrt_lt' (by norm_num)]; norm_num [rho]
lemma radius_sq : radius^2=rho := Real.sq_sqrt rho_pos.le

def U (a : ℕ → Wave Ω) (y : Ω) : ℝ := ∑ i ∈ range 33, ‖a i y‖^2*rho^i
lemma U0 (a : ℕ → Wave Ω) (y : Ω) : 0≤U a y := sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_pos rho_pos i).le

lemma integral_cauchy (f : C(Torus,ℝ)) : (∫ x, f x ∂haar)^2 ≤ ∫ x, f x^2 ∂haar := by
  let c := ∫ x, f x ∂haar
  have h := integral_nonneg (μ:=haar) (fun x ↦ sq_nonneg (f x-c))
  have he (x : Torus) : (f x-c)^2 = f x^2-2*c*f x+c^2 := by ring
  have hi (w : Torus → ℝ) (hw : Continuous w) : Integrable w haar :=
    hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he] at h
  rw [integral_add (f:=fun x ↦ f x^2-2*c*f x) (g:=fun _ ↦ c^2) (hi _ (by fun_prop)) (integrable_const _),
    integral_sub (f:=fun x ↦ f x^2) (g:=fun x ↦ 2*c*f x) (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_const_mul] at h
  simp [integral_const] at h
  change c^2 ≤ _
  change 0 ≤ _-2*c*c+c^2 at h
  linarith

lemma U_bound (G : Family Ω) (y : Ω) : U G.coef y ^ 2 ≤ G.meanPower radius radius_pos.le radius_lt 2 y := by
  have h := G.spectral y radius_pos.le radius_lt
  rw [radius_sq] at h
  have hu : U G.coef y ≤ G.meanPower radius radius_pos.le radius_lt 1 y := by
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_pos rho_pos i).le)
  apply (pow_le_pow_left₀ (U0 ..) hu 2).trans
  let f : C(Torus,ℝ) := ⟨fun x ↦ ‖G.F y (radius*phase x)‖^2,
    ((G.circ radius radius_pos.le radius_lt).curry y).continuous.norm.pow 2⟩
  have hfe (x : Torus) : f x = ‖G.F y (radius*phase x)‖^2 := rfl
  have hh := integral_cauchy f
  simp only [hfe,← pow_mul] at hh
  change (∫ x : Torus, ‖G.F y (radius*phase x)‖^(2*1) ∂haar)^2 ≤ ∫ x : Torus, ‖G.F y (radius*phase x)‖^(2*2) ∂haar
  simpa only [Nat.mul_one] using hh

lemma coord_bound (a : ℕ → Wave Ω) (y : Ω) (p : Pt) (hp : p.1+p.2≤32) :
    rho^32*‖products a p y‖^2 ≤ U a y ^ 2 := by
  have hi (i : ℕ) (h : i≤32) : ‖a i y‖^2*rho^i ≤ U a y :=
    single_le_sum (f:=fun j ↦ ‖a j y‖^2*rho^j) (fun j _ ↦ mul_nonneg (sq_nonneg _) (pow_pos rho_pos j).le)
      (mem_range.mpr (by omega : i<33))
  have h₁ := mul_le_mul (hi p.1 (by omega)) (hi p.2 (by omega))
    (mul_nonneg (sq_nonneg _) (pow_pos rho_pos _).le) (U0 a y)
  have h₂ : rho^32 ≤ rho^(p.1+p.2) := pow_le_pow_of_le_one rho_pos.le rho_le hp
  rw [pow_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖products a p y‖)
  simp only [products,ContinuousMap.mul_apply,norm_mul,mul_pow] at *
  nlinarith only [h₁,h₃]

lemma entry_bound (S : State Ω) (G : Family Ω) (p q : Pt) (hp : p.1+p.2≤32) (hq : q.1+q.2≤32) :
    |raw S G.coef p q| ≤ (rho^32)⁻¹*S.E (G.meanPower radius radius_pos.le radius_lt 2) := by
  let v := G.meanPower radius radius_pos.le radius_lt 2
  let f := products G.coef p
  let g := products G.coef q
  have hh (y : Ω) : |pairing f g y| ≤ (rho^32)⁻¹*v y := by
    have h₁ := (coord_bound G.coef y p hp).trans (U_bound G y)
    have h₂ := (coord_bound G.coef y q hq).trans (U_bound G y)
    have hρ : 0<rho^32 := pow_pos rho_pos _
    change rho^32*‖f y‖^2 ≤ v y at h₁
    change rho^32*‖g y‖^2 ≤ v y at h₂
    rw [← diag_norm, pairing_apply] at h₁ h₂
    apply abs_le.mpr
    rw [inv_mul_eq_div,← neg_div]
    refine ⟨(div_le_iff₀ hρ).mpr ?_,(le_div_iff₀ hρ).mpr ?_⟩ <;>
      simp only [pairing_apply] <;> nlinarith only [h₁,h₂,
        mul_nonneg hρ.le (sq_nonneg ((f y).re+(g y).re)),mul_nonneg hρ.le (sq_nonneg ((f y).im+(g y).im)),
        mul_nonneg hρ.le (sq_nonneg ((f y).re-(g y).re)),mul_nonneg hρ.le (sq_nonneg ((f y).im-(g y).im))]
  have h₁ := state_mono S (f:=-((rho^32)⁻¹ • v)) (g:=pairing f g) (fun y ↦ (abs_le.mp (hh y)).1)
  have h₂ := state_mono S (f:=pairing f g) (g:=(rho^32)⁻¹ • v) (fun y ↦ (abs_le.mp (hh y)).2)
  change |S.E (pairing f g)| ≤ (rho^32)⁻¹*S.E v
  exact abs_le.mpr (by simpa only [map_neg,map_smul,smul_eq_mul] using And.intro h₁ h₂)

end ETTrace
