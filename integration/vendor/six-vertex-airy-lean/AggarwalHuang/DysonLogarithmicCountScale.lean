import AggarwalHuang.DysonPhaseLogPolynomialBudget

/-!
# Converting the contour logarithmic budget to the paper's count scale
-/

namespace AggarwalHuang

noncomputable section

theorem dyson_log_two_le_log_count {N : ℝ} (hN : 2 ≤ N) :
    (1/2 : ℝ) ≤ Real.log N := by
  have hTwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hMono := Real.log_le_log (by norm_num : (0:ℝ)<2) hN
  norm_num at hTwo
  linarith only [hTwo,hMono]

theorem dyson_log_saddle_prefactor_le_count {N P D : ℝ} (hN : 2 ≤ N)
    (hP : 0 < P) (hD : 1 ≤ D) (hScale : P ≤ N^D) :
    Real.log 768+6*Real.log P+16 ≤ 48*D*Real.log N := by
  have hNPos : 0 < N := by linarith only [hN]
  have hLogN := dyson_log_two_le_log_count hN
  have hConstant : Real.log 768 ≤ 10*Real.log N := by
    have hBound := Real.log_le_log (by norm_num : (0:ℝ)<768)
      (by norm_num : (768:ℝ)≤2^10)
    rw [Real.log_pow] at hBound
    have hMono := Real.log_le_log (by norm_num : (0:ℝ)<2) hN
    norm_num only [Nat.cast_ofNat] at hBound
    linarith only [hBound,hMono]
  have hLogP := Real.log_le_log hP hScale
  rw [Real.log_rpow hNPos] at hLogP
  have hProduct := mul_le_mul_of_nonneg_right hD (show 0 ≤ Real.log N by linarith only [hLogN])
  nlinarith only [hConstant,hLogN,hLogP,hProduct]

theorem dyson_log_rectangle_prefactor_le_count {N P D : ℝ} (hN : 2 ≤ N)
    (hP : 0 < P) (hD : 1 ≤ D) (hScale : P ≤ N^D) :
    3*(Real.log 768+6*Real.log P)+48 ≤ 144*D*Real.log N := by
  have h := dyson_log_saddle_prefactor_le_count hN hP hD hScale
  linarith only [h]

end

end AggarwalHuang
