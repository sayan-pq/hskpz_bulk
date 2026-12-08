import AggarwalHuang.DysonLogarithmicCountScale

/-! # Explicit logarithmic prefactors for mixed local and far contours -/

namespace AggarwalHuang

noncomputable section

def dysonNearFarLogConstant (P : ℝ) : ℝ :=
  2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+4401

theorem dysonNearFarLogConstant_bounds {P : ℝ} (hP : 2 ≤ P) :
    11 ≤ dysonNearFarLogConstant P ∧ dysonNearFarLogConstant P ≤ 10000*Real.log P := by
  have hL := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ Real.log P := by linarith only [hL]
  have h768 : Real.log 768 ≤ 10*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<768) (by norm_num : (768:ℝ)≤2^10)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · unfold dysonNearFarLogConstant
    linarith only [hL0,hLog768,hLog2]
  · unfold dysonNearFarLogConstant
    linarith only [h768,h2,hL]

theorem nearFar_linear_log_bound_le_factorized {C q r s : ℝ}
    (hC : 11 ≤ C) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    C+11*(q+r+s) ≤ C*(1+q)*(1+r)*(1+s) := by
  have hSum : 0 ≤ q+r+s := by positivity
  have hLinear := mul_le_mul_of_nonneg_right hC hSum
  have hProduct : 1+q+r+s ≤ (1+q)*(1+r)*(1+s) := by
    have hQR := mul_nonneg hq hr
    have hQS := mul_nonneg hq hs
    have hRS := mul_nonneg hr hs
    have hQRS := mul_nonneg hQR hs
    nlinarith only [hQR,hQS,hRS,hQRS]
  have hScaled := mul_le_mul_of_nonneg_left hProduct (by linarith only [hC] : 0 ≤ C)
  nlinarith only [hLinear,hScaled]

theorem nearFar_three_local_integral_log_eight_budget {P : ℝ} (hP : 2 ≤ P) :
    6000*9*225*64*(4*dysonNearFarLogConstant P)^4*(182*Real.log P)^3 ≤
      1000000000000000000000000000000000000*Real.log P^8 := by
  let L := Real.log P
  have hL : (1/2:ℝ) ≤ L := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ L := by linarith only [hL]
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP
  have hC0 : 0 ≤ 4*dysonNearFarLogConstant P := by linarith only [hC]
  have hCUpper : 4*dysonNearFarLogConstant P ≤ 40000*L := by
    change dysonNearFarLogConstant P ≤ 10000*L at hCB
    linarith only [hCB]
  have hPow := pow_le_pow_left₀ hC0 hCUpper 4
  have hScaled := mul_le_mul_of_nonneg_left hPow
    (by positivity : 0 ≤ 6000*9*225*64*(182*L)^3)
  have hLift := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0 7)
  change 6000*9*225*64*(4*dysonNearFarLogConstant P)^4*(182*L)^3 ≤
    1000000000000000000000000000000000000*L^8
  nlinarith only [hScaled,hLift,pow_nonneg hL0 8]

end
end AggarwalHuang
