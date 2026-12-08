import AggarwalHuang.DysonLogarithmicCountScale

/-!
# The fourth-power logarithmic budget for a genuine pole-pair integral
-/

namespace AggarwalHuang

noncomputable section

theorem dyson_mixed_pole_pair_logarithmic_budget {P : ℝ} (hP : 2 ≤ P) :
    200000*(2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1)^2*
      (2+2*Real.log P)^2 ≤ 10000000000*(Real.log P)^4 := by
  let L := Real.log P
  have hL : (1/2:ℝ) ≤ L := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ L := by linarith only [hL]
  have h768 : Real.log 768 ≤ 10*L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<768) (by norm_num : (768:ℝ)≤2^10)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    change Real.log 2 ≤ L at h2
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hP
  let A := 2*(Real.log 768+6*L)+Real.log 2+2*L+1
  let B := 2+2*L
  have hA : A ≤ 37*L := by dsimp only [A];linarith only [h768,h2,hL]
  have hB : B ≤ 6*L := by dsimp only [B];linarith only [hL]
  have hA0 : 0 ≤ A := by
    have hLog768 := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have hLog2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    dsimp only [A]
    linarith only [hLog768,hLog2,hL0]
  have hB0 : 0 ≤ B := by dsimp only [B];linarith only [hL0]
  have hASq := (sq_le_sq₀ hA0 (by positivity : 0 ≤ 37*L)).mpr hA
  have hBSq := (sq_le_sq₀ hB0 (by positivity : 0 ≤ 6*L)).mpr hB
  have hProd := mul_le_mul hASq hBSq (sq_nonneg B) (sq_nonneg (37*L))
  have hScaled := mul_le_mul_of_nonneg_left hProd (by norm_num : (0:ℝ)≤200000)
  change 200000*A^2*B^2 ≤ 10000000000*L^4
  nlinarith only [hScaled,pow_nonneg hL0 4]

end
end AggarwalHuang
