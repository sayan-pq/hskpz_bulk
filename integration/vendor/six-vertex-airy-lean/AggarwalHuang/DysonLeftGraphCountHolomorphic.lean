import AggarwalHuang.DysonGraphCountExtension
import AggarwalHuang.VerticalLineCauchyDifferentiability
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # One holomorphic extension of the same-observation count transform on the left -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem differentiableOn_verticalGaussianDoublePole_left (p : Polynomial ℂ) {t : ℝ}
    (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ y : ℝ,
      gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/(verticalLinePoint c y-z)^2)
      {z : ℂ | z.re < c} := by
  let G := fun z : ℂ => ∫ y : ℝ,gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/(verticalLinePoint c y-z)
  have hI := integrable_gaussianInverseHeatIntegrand_vertical p ht E c
  have hGD : DifferentiableOn ℂ G {z : ℂ | z.re < c} := fun z hz =>
    (hasDerivAt_verticalLineCauchy_integral hI c (ne_of_gt hz)).differentiableAt.differentiableWithinAt
  apply (hGD.deriv (isOpen_lt Complex.continuous_re continuous_const)).congr
  intro z hz
  exact (hasDerivAt_verticalLineCauchy_integral hI c (ne_of_gt hz)).deriv.symm

theorem differentiableOn_dysonVerticalCountKernel_upper_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (dysonVerticalCountKernel x t E c) {z : ℂ | 0 < z.im ∧ z.re < c} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hF : Differentiable ℂ F := differentiable_gaussianInverseHeatIntegrand _ _ _
  have hNZ (z : ℂ) (hz : 0 < z.im ∧ z.re < c) : F z ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    exact hz.1.ne' (by rw [he];simp only [Complex.ofReal_im])
  have hFOn : DifferentiableOn ℂ F {z : ℂ | 0 < z.im ∧ z.re < c} := hF.differentiableOn
  have hInv := hFOn.inv hNZ
  have hDouble := (differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c).mono
    (show {z : ℂ | 0 < z.im ∧ z.re < c} ⊆ {z : ℂ | z.re < c} from fun _ hz => hz.2)
  exact hInv.mul hDouble

theorem dysonGraphCountIntegrand_eq_verticalKernel_of_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(γ.path y).re| ≤ B) (hV : AEStronglyMeasurable γ.velocity volume)
    (hM : ∀ y,‖γ.velocity y‖ ≤ M) {z : ℂ} (hLeft : z.re < (γ.path z.im).re) (hc : z.re < c) :
    dysonGraphCountIntegrand x t E γ z=I*dysonVerticalCountKernel x t E c z := by
  rw [dysonGraphCountIntegrand_eq_extension_of_separated x ht E c γ hB hV hM (ne_of_gt hLeft) hc]
  dsimp only [dysonGraphCountExtension,dysonGraphCutLogDerivative]
  rw [if_neg (not_lt_of_ge hLeft.le),mul_zero,sub_zero]

theorem dysonGraph_normalized_doublePole_eq_verticalKernel_of_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(γ.path y).re| ≤ B) (hV : AEStronglyMeasurable γ.velocity volume)
    (hM : ∀ y,‖γ.velocity y‖ ≤ M) {z : ℂ} (hLeft : z.re < (γ.path z.im).re) (hc : z.re < c) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
      (∫ y : ℝ,γ.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (γ.path y)/(γ.path y-z)^2))=
      I*dysonVerticalCountKernel x t E c z := by
  rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole γ hB hV hM (dysonStartingPolynomial x) ht E z
    (ne_of_gt hLeft)]
  exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c γ hB hV hM hLeft hc

end
end AggarwalHuang
