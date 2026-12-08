import AggarwalHuang.DysonMixedSteepGaussianPolePairPoint
import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.DysonSteepPhaseCycle

/-! # The original colored Gaussian phase pair with its actual complex endpoint logarithm -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonColoredEndpointLogPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b E : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (e f j : Bool) (p : ℝ×ℝ) : ℂ :=
  let w := positiveCurveExtension W s₁ p.1
  let z := positiveCurveExtension Z s₂ p.2
  let d₁ := (deriv (finiteDysonPhase t a x) w)⁻¹
  let d₂ := (deriv (finiteDysonPhase t b x) z)⁻¹
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  dysonConjugateIf e d₁*dysonConjugateIf f d₂*
    (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
    (dysonConjugateIf e w-dysonConjugateIf f z)^2*
    Complex.log (dysonConjugateIf f z-dysonConjugateIf j z₀)

theorem measurable_dysonColoredEndpointLogPhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ z₀ : ℂ) (e f j : Bool) :
    Measurable (dysonColoredEndpointLogPhaseKernel x t a b E W Z s₁ s₂ z₀ e f j) := by
  have hW := measurable_positiveComplexCurveExtension W s₁
  have hZ := measurable_positiveComplexCurveExtension Z s₂
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hF : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) := by
    unfold gaussianInverseHeatIntegrand
    fun_prop
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  unfold dysonColoredEndpointLogPhaseKernel
  fun_prop

end
end AggarwalHuang
