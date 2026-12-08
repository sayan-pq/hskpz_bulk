import AggarwalHuang.DysonVarianceTwoPoleCycle
import AggarwalHuang.VerticalLineCauchyDifferentiability
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The original Gaussian two-pole integral is holomorphic through its diagonal

Each pole variable can be differentiated anywhere off the exterior
vertical line. No inequality between the two poles is required.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 700000

theorem gaussianTwoPoleLineIntegral_symm (p : Polynomial ℂ) (t E c : ℝ) (z₁ z₂ : ℂ) :
    gaussianTwoPoleLineIntegral p t E c z₁ z₂=gaussianTwoPoleLineIntegral p t E c z₂ z₁ := by
  unfold gaussianTwoPoleLineIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
      ((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂))=
      gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
        ((verticalLinePoint c y-z₂)*(verticalLinePoint c y-z₁))
    rw [mul_comm (verticalLinePoint c y-z₁) (verticalLinePoint c y-z₂)]

theorem hasDerivAt_gaussianTwoPoleLineIntegral_left (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) {z₁ z₂ : ℂ} (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) :
    HasDerivAt (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c ζ z₂)
      (∫ y,gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
        ((verticalLinePoint c y-z₁)^2*(verticalLinePoint c y-z₂))) z₁ := by
  let H (y : ℝ) := gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/(verticalLinePoint c y-z₂)
  have hH : Integrable H := by
    simpa only [pow_one] using integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z₂ hc₂ 1
  have hD := hasDerivAt_verticalLineCauchy_integral hH c hc₁
  convert hD using 1
  · funext ζ
    unfold gaussianTwoPoleLineIntegral
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [H];simp only [div_eq_mul_inv,mul_inv_rev];ring
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [H];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem hasDerivAt_gaussianTwoPoleLineIntegral_right (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) {z₁ z₂ : ℂ} (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) :
    HasDerivAt (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c z₁ ζ)
      (∫ y,gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
        ((verticalLinePoint c y-z₂)^2*(verticalLinePoint c y-z₁))) z₂ := by
  have h := hasDerivAt_gaussianTwoPoleLineIntegral_left p ht E c hc₂ hc₁
  have hEq : (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c ζ z₁)=
      (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c z₁ ζ) :=
    funext fun ζ => gaussianTwoPoleLineIntegral_symm p t E c ζ z₁
  rw [hEq] at h
  exact h

theorem analyticOnNhd_gaussianTwoPoleLineIntegral_left (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) {z₂ : ℂ} (hc₂ : c ≠ z₂.re) :
    AnalyticOnNhd ℂ (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c ζ z₂) {ζ | c ≠ ζ.re} := by
  have hDiff : DifferentiableOn ℂ (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c ζ z₂) {ζ | c ≠ ζ.re} :=
    fun ζ hζ => (hasDerivAt_gaussianTwoPoleLineIntegral_left p ht E c hζ hc₂).differentiableAt.differentiableWithinAt
  exact hDiff.analyticOnNhd (isOpen_ne_fun continuous_const Complex.continuous_re)

theorem analyticOnNhd_gaussianTwoPoleLineIntegral_right (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) {z₁ : ℂ} (hc₁ : c ≠ z₁.re) :
    AnalyticOnNhd ℂ (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c z₁ ζ) {ζ | c ≠ ζ.re} := by
  have hDiff : DifferentiableOn ℂ (fun ζ : ℂ => gaussianTwoPoleLineIntegral p t E c z₁ ζ) {ζ | c ≠ ζ.re} :=
    fun ζ hζ => (hasDerivAt_gaussianTwoPoleLineIntegral_right p ht E c hc₁ hζ).differentiableAt.differentiableWithinAt
  exact hDiff.analyticOnNhd (isOpen_ne_fun continuous_const Complex.continuous_re)

end
end AggarwalHuang
