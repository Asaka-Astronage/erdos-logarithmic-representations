module

public import Levels

@[expose] public section

/-! Numerical end of the angular filtering estimate. The same constants work
when the squared radial mass varies from scale to scale. -/
namespace ETJets
noncomputable section

def capRatio : ℝ := 8-4*Real.sqrt 3

theorem capRatio_lt : capRatio < (134:ℝ)/125 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold capRatio
  nlinarith [Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 3 - 433/250)]

theorem chord_le_ratio (m : ℝ) : 8*m-12-m^2  ≤  capRatio*m := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold capRatio
  nlinarith [sq_nonneg (m - 2*Real.sqrt 3)]

theorem filtered_upper {q m c v : ℝ} (hc : c^2 ≤ m)
    (hq : q ≤ 8*m-12-v) (hv : 4*(m-c^2) ≤ v-m^2) : q ≤ capRatio*c^2 := by
  have hB : capRatio  ≤  4 := by
    unfold capRatio
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  nlinarith only [chord_le_ratio m,hq,hv,mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hc)]

theorem filtered_ratio_strict {q m c w v : ℝ} (hc1 : 1 ≤ c) (hc : c^2 ≤ m)
    (hq : q ≤ 8*m-12-v) (hv : 4*(m-c^2) ≤ v-m^2)
    (hw : (99999:ℝ)/100000*c  ≤  w) : q < (134:ℝ)/125*w^2 := by
  have h := filtered_upper hc hq hv
  have hx : capRatio < (134:ℝ)/125*(99999/100000)^2 := by
    unfold capRatio
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hlow : (173204:ℝ)/100000 < Real.sqrt 3 := by
      by_contra! he
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr he)
        (show 0  ≤  173204/100000 + Real.sqrt 3 by positivity)]
    linarith
  have hpos : 0 < c^2 := by positivity
  have hw2 := pow_le_pow_left₀ (show 0  ≤  (99999:ℝ)/100000*c by positivity) hw 2
  nlinarith only [h,mul_lt_mul_of_pos_right hx hpos,hw2]

end
end ETJets
