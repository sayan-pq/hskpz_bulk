import AggarwalHuang.ReflectedGaussianPolePairDomination

/-! # A finite Morse coordinate removes the small-phase reciprocal singularity -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1100000

theorem norm_reflected_morse_far_gaussian_pair_le
    {R β q C : ℝ} (hR : 0 ≤ R) (hβ : 0 ≤ β) (hq : 0 < q)
    {w z d₁ d₂ : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) (hDist : 0 < ‖w-z‖)
    (hPair : R*‖d₁‖*‖d₂‖/‖w-z‖^2 ≤ 160*(1+q⁻¹)*(C*(1+q))^2)
    (F : ℂ → ℂ) (e f : Bool)
    (hRatio : ‖F (dysonConjugateIf e w)/F (dysonConjugateIf f z)‖ ≤ Real.exp (-(β+q)/2)) :
    R*‖dysonConjugateIf e d₁*dysonConjugateIf f d₂*
      (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
      (dysonConjugateIf e w-dysonConjugateIf f z)^2‖ ≤
        160*C^2*halfExponentialQuarticPoleWeight q := by
  have hRefDist := norm_sub_le_norm_conjugateIf_sub hw hz e f
  have hSq := (sq_le_sq₀ (norm_nonneg (w-z)) (norm_nonneg _)).mpr hRefDist
  have hBare : R*‖d₁‖*‖d₂‖/‖dysonConjugateIf e w-dysonConjugateIf f z‖^2 ≤
      160*(1+q⁻¹)*(C*(1+q))^2 :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ R*‖d₁‖*‖d₂‖) (sq_pos_of_pos hDist) hSq).trans hPair
  have hDecay : Real.exp (-(β+q)/2) ≤ Real.exp (-q/2) :=
    Real.exp_le_exp.mpr (by linarith only [hβ])
  have hNorm : R*‖dysonConjugateIf e d₁*dysonConjugateIf f d₂*
      (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
      (dysonConjugateIf e w-dysonConjugateIf f z)^2‖=
      (R*‖d₁‖*‖d₂‖/‖dysonConjugateIf e w-dysonConjugateIf f z‖^2)*
        ‖F (dysonConjugateIf e w)/F (dysonConjugateIf f z)‖ := by
    simp only [norm_div,norm_pow,norm_mul,norm_dysonConjugateIf]
    ring
  rw [hNorm]
  have hMain := mul_le_mul hBare (hRatio.trans hDecay) (norm_nonneg _)
    (by positivity : 0 ≤ 160*(1+q⁻¹)*(C*(1+q))^2)
  have hPoly := pow_le_pow_right₀ (by linarith only [hq] : 1 ≤ 1+q) (by norm_num : (2:ℕ) ≤ 4)
  have hPower := mul_le_mul_of_nonneg_left hPoly
    (by positivity : 0 ≤ 160*C^2*(1+q⁻¹)*Real.exp (-q/2))
  apply hMain.trans
  dsimp only [halfExponentialQuarticPoleWeight]
  convert hPower using 1 <;> ring

end
end AggarwalHuang
