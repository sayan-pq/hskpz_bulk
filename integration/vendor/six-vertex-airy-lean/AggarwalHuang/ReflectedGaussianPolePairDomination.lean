import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel
import AggarwalHuang.HalfExponentialQuarticPoleMoment
import AggarwalHuang.DysonNearFarLogarithmicBudget

/-! # A half-decay quartic envelope for genuine reflected Gaussian pole pairs -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_reflected_gaussian_pole_pair_le_half_quartic
    {q r C : ℝ} (hq : 0 < q) (hr : 0 < r) (hC : 11 ≤ C)
    {w z d₁ d₂ : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) (hDist : 0 < ‖w-z‖)
    (hPair : ‖d₁‖*‖d₂‖/‖w-z‖^2 ≤
      64*(1+q⁻¹)*(1+r⁻¹)*(1+(Real.log (‖w-star z‖/‖w-z‖))^2))
    (hLog : |Real.log (‖w-star z‖/‖w-z‖)| ≤ C+11*(q+r))
    (F : ℂ → ℂ) (e f : Bool)
    (hRatio : ‖F (dysonConjugateIf e w)/F (dysonConjugateIf f z)‖ ≤ Real.exp (-(q+r)/2)) :
    ‖dysonConjugateIf e d₁*dysonConjugateIf f d₂*
      (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
      (dysonConjugateIf e w-dysonConjugateIf f z)^2‖ ≤
        128*C^2*halfExponentialQuarticPoleWeight q*halfExponentialQuarticPoleWeight r := by
  let L := Real.log (‖w-star z‖/‖w-z‖)
  let M := C*(1+q)*(1+r)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hM0 : 0 ≤ M := by dsimp only [M];positivity
  have hFactor : C+11*(q+r) ≤ M := by
    simpa only [add_zero,mul_one] using nearFar_linear_log_bound_le_factorized hC hq.le hr.le le_rfl
  have hLSq : L^2 ≤ M^2 := by
    have h := (sq_le_sq₀ (abs_nonneg L) hM0).mpr (hLog.trans hFactor)
    simpa only [sq_abs] using h
  have hM1 : 1 ≤ M := by
    have hProd : 1 ≤ (1+q)*(1+r) := by nlinarith only [hq,hr,mul_nonneg hq.le hr.le]
    have h := mul_le_mul_of_nonneg_left hProd hC0
    dsimp only [M]
    nlinarith only [h,hC]
  have hLS : 1+L^2 ≤ 2*M^2 := by nlinarith only [hLSq,hM1,sq_nonneg (M-1)]
  have hRefDist := norm_sub_le_norm_conjugateIf_sub hw hz e f
  have hSq := (sq_le_sq₀ (norm_nonneg (w-z)) (norm_nonneg _)).mpr hRefDist
  have hBare : ‖d₁‖*‖d₂‖/‖dysonConjugateIf e w-dysonConjugateIf f z‖^2 ≤
      128*C^2*(1+q⁻¹)*(1+r⁻¹)*(1+q)^2*(1+r)^2 := by
    have hRef := div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg d₁) (norm_nonneg d₂))
      (sq_pos_of_pos hDist) hSq
    have hLogScaled := mul_le_mul_of_nonneg_left hLS
      (by positivity : 0 ≤ 64*(1+q⁻¹)*(1+r⁻¹))
    exact hRef.trans (hPair.trans (hLogScaled.trans_eq (by dsimp only [M];ring)))
  have hNorm :
      ‖dysonConjugateIf e d₁*dysonConjugateIf f d₂*
        (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
        (dysonConjugateIf e w-dysonConjugateIf f z)^2‖=
      (‖d₁‖*‖d₂‖/‖dysonConjugateIf e w-dysonConjugateIf f z‖^2)*
        ‖F (dysonConjugateIf e w)/F (dysonConjugateIf f z)‖ := by
    simp only [norm_div,norm_pow,norm_mul,norm_dysonConjugateIf]
    ring
  rw [hNorm]
  have h := mul_le_mul hBare hRatio (norm_nonneg _)
    (by positivity : 0 ≤ 128*C^2*(1+q⁻¹)*(1+r⁻¹)*(1+q)^2*(1+r)^2)
  have hExp : Real.exp (-(q+r)/2)=Real.exp (-q/2)*Real.exp (-r/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hExp] at h
  have hPoly := mul_le_mul
    (pow_le_pow_right₀ (by linarith only [hq] : 1 ≤ 1+q) (by norm_num : (2:ℕ) ≤ 4))
    (pow_le_pow_right₀ (by linarith only [hr] : 1 ≤ 1+r) (by norm_num : (2:ℕ) ≤ 4))
    (by positivity : 0 ≤ (1+r)^2) (by positivity : 0 ≤ (1+q)^4)
  have hScaled := mul_le_mul_of_nonneg_left hPoly
    (by positivity : 0 ≤ 128*C^2*(1+q⁻¹)*(1+r⁻¹)*Real.exp (-q/2)*Real.exp (-r/2))
  apply h.trans
  dsimp only [halfExponentialQuarticPoleWeight]
  convert hScaled using 1 <;> ring

end
end AggarwalHuang
