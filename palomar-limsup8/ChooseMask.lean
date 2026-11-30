module

public import CapMean

@[expose] public section
open ET749 ETWave ETRadial ETEval ETMean ETCircle ETFilter ETJets ETCap Filter Set
open scoped Topology Pointwise
set_option linter.concreteInstances false
noncomputable section
namespace ETCap

variable [ETMean.Windows]

theorem choose_mask_of_level (A : Set ℕ) {N : ℕ} (hA : ∀ n≥N, n∈A+A) {K : ℝ}
    (hK : ∀ n, (r A n:ℝ) ≤ K)
    (hlevel : scalar (V A) ≤ 8*scalar (fun t ↦ X A t^2)-12) :
    ∃ H : ℕ, 0<H ∧ 0<scalar (weightedEnergy A (mask H) 1) ∧
      scalar (weightedEnergy A (mask H) 2) < (134:ℝ)/125*(scalar (weightedEnergy A (mask H) 1))^2 := by
  let δ := (400000*(K^2+1))⁻¹
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (400000/(4*δ))
  have hH' : 0<(H:ℝ) := lt_trans (by positivity) hH
  have trm : (4*δ)⁻¹*(H:ℝ)⁻¹ ≤ (1:ℝ)/400000 := by
    rw [← mul_inv]
    have h := (div_lt_iff₀ (by positivity : 0<4*δ)).mp hH
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have loss : δ*K^2 ≤ (1:ℝ)/400000 := by
    dsimp [δ]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hx := regular_X A hK
  let c := scalar (X A)
  let m := scalar (fun t ↦ X A t^2)
  let v := scalar (fun t ↦ (X A t^2)^2)
  have hx1 := X_tail A hA hK
  have hc : 1≤c := by simpa [c,scalar_const] using tail_mono (regular.const 1) hx hx1
  have hcm : c^2 ≤ m := mean_sq_ge hx.good
  have hv : 4*(m-c^2) ≤ v-m^2 := by
    apply variance_gap hx.good
    obtain ⟨a,ha⟩ := eventually_atTop.mp hx1
    filter_upwards [bot_atTop.eventually_ge_atTop a] with k hk t ht
    exact ha t (hk.trans ht.1)
  let w := scalar (weightedEnergy A (mask H) 1)
  have hw : c-w ≤ (1:ℝ)/100000 := by
    have h := tail_mono (hx.sub (regular_mask_X A H hK)) (regular.const ((1:ℝ)/100000)) (.of_forall fun t ↦
      (linear_loss A H hK t hd).trans (by linarith only [loss,trm]))
    simpa [c,w,scalar_sub hx (regular_mask_X A H hK),scalar_const] using h
  have hlow : (99999:ℝ)/100000*c ≤ w := by linarith
  have hn : 0<H := by exact_mod_cast hH'
  have hq := (filtered_mean A hn hK).trans (sub_le_sub_right hlevel v)
  exact ⟨H,hn,by change 0<w; linarith,filtered_ratio_strict hc hcm hq hv hlow⟩

theorem choose_mask (A : Set ℕ) {N : ℕ} (hA : ∀ n≥N, n∈A+A) (h7 : ∀ n≥N, r A n≤7) :
    ∃ H : ℕ, 0<H ∧ 0<scalar (weightedEnergy A (mask H) 1) ∧
      scalar (weightedEnergy A (mask H) 2) < (134:ℝ)/125*(scalar (weightedEnergy A (mask H) 1))^2 := by
  obtain ⟨K,_,hK⟩ := bdd_r_of_tail h7
  exact choose_mask_of_level A hA hK (level_mean A hA h7 hK)

#print axioms choose_mask
end ETCap
