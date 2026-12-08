import AggarwalHuang.PolynomialComplexGrowthBound
import Mathlib.Analysis.Calculus.MeanValue

/-! # A regular Gaussian difference quotient on a thin left strip, including coincident points -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 2400000

theorem norm_deriv_gaussian_left_strip_le (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E L X : ℝ) (z : ℂ) (hL : L ≤ z.re) (hE : z.re ≤ E)
    (hX : |z.re| ≤ X) (hY : |z.im| ≤ 1) :
    let D := gaussianInverseHeatDerivativePolynomial p t E
    ‖deriv (gaussianInverseHeatIntegrand p t E) z‖ ≤
      polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp ((L-E)^2/(2*t)) := by
  intro D
  have hNorm : ‖z‖ ≤ X+1 := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hX hY)
  have hP := norm_polynomial_eval_le_coeff_norm_sum D z
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
    (show 1+‖z‖ ≤ 2+X by linarith only [hNorm]) D.natDegree
  have hPoly := hP.trans (mul_le_mul_of_nonneg_left hPow (polynomialCoeffNormSum_nonneg D))
  have hSq := pow_le_pow_left₀ (sub_nonneg.mpr hE)
    (show E-z.re ≤ E-L by linarith only [hL]) 2
  have hRe : ((z-(E:ℂ))^2/((2*t:ℝ):ℂ)).re=((z.re-E)^2-z.im^2)/(2*t) := by
    simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  have hExp : Real.exp (((z-(E:ℂ))^2/((2*t:ℝ):ℂ)).re) ≤ Real.exp ((L-E)^2/(2*t)) := by
    apply Real.exp_le_exp.mpr
    rw [hRe]
    apply div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 2*t)
    nlinarith only [hSq,sq_nonneg z.im]
  rw [deriv_gaussianInverseHeatIntegrand_eq p ht E]
  change ‖gaussianInverseHeatIntegrand D t E z‖ ≤ _
  unfold gaussianInverseHeatIntegrand
  rw [norm_mul,Complex.norm_exp]
  exact mul_le_mul hPoly hExp (Real.exp_nonneg _) (mul_nonneg
    (polynomialCoeffNormSum_nonneg D) (pow_nonneg (by linarith only [hX,abs_nonneg z.re] : 0 ≤ 2+X) _))

theorem norm_gaussian_left_strip_difference_quotient_le (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E L X : ℝ) (z₁ z₂ : ℂ)
    (hL₁ : L ≤ z₁.re) (hL₂ : L ≤ z₂.re) (hE₁ : z₁.re ≤ E) (hE₂ : z₂.re ≤ E)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X) (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let D := gaussianInverseHeatDerivativePolynomial p t E
    ‖(gaussianInverseHeatIntegrand p t E z₁-gaussianInverseHeatIntegrand p t E z₂)/(z₁-z₂)‖ ≤
      polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp ((L-E)^2/(2*t)) := by
  intro D
  let B := polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp ((L-E)^2/(2*t))
  let S := (Complex.reCLM ⁻¹' Icc L E) ∩ (Complex.reCLM ⁻¹' Icc (-X) X) ∩
    (Complex.imCLM ⁻¹' Icc (-1:ℝ) 1)
  have hS : Convex ℝ S := (((convex_Icc L E).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc (-X) X).linear_preimage Complex.reCLM.toLinearMap)).inter
      ((convex_Icc (-1:ℝ) 1).linear_preimage Complex.imCLM.toLinearMap)
  have h₁ : z₁ ∈ S := ⟨⟨⟨hL₁,hE₁⟩,abs_le.mp hX₁⟩,abs_le.mp hY₁⟩
  have h₂ : z₂ ∈ S := ⟨⟨⟨hL₂,hE₂⟩,abs_le.mp hX₂⟩,abs_le.mp hY₂⟩
  have hBound (w : ℂ) (hw : w ∈ S) : ‖deriv (gaussianInverseHeatIntegrand p t E) w‖ ≤ B :=
    norm_deriv_gaussian_left_strip_le p ht E L X w hw.1.1.1 hw.1.1.2 (abs_le.mpr hw.1.2) (abs_le.mpr hw.2)
  by_cases hEq : z₁=z₂
  · rw [hEq,sub_self,zero_div,norm_zero]
    have hX0 : 0 ≤ X := (abs_nonneg z₁.re).trans hX₁
    exact mul_nonneg (mul_nonneg (polynomialCoeffNormSum_nonneg D) (pow_nonneg (by positivity) _)) (Real.exp_nonneg _)
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w (_ : w ∈ S) => (differentiable_gaussianInverseHeatIntegrand p t E w).hasDerivAt.hasDerivWithinAt)
    hBound hS h₂ h₁
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr hMV

end
end AggarwalHuang
