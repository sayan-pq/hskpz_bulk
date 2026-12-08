import AggarwalHuang.DeformedDysonVarianceCycleContour
import AggarwalHuang.DysonCovarianceCyclePhysicalIntegral
import AggarwalHuang.DeformedDysonCountCovariance

/-!
# Exact separated-threshold covariance contour formulas

The actual covariance of two upper counts is represented by the mixed
four-pole cycle. Every physical and contour product integral is genuinely
absolutely convergent on the original separated exterior contours.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem deformedDysonCountCovariance_eq_separated_sixfold {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL a b : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (hab : b ≤ a) :
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ∫ q,dysonVarianceCycleSeparatedIntegrand x t b cR cL r q
          ∂dysonCovarianceCycleMeasure a b := by
  let ν := (volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2*Real.pi)))
  let μ := dysonCovariancePhysicalMeasure a b
  let P := (((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)
  have hI := integrable_dysonCovarianceCycleSeparatedIntegrand ht hr hcR hcL x hInside hab
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t b cR cL r) (μ.prod (ν.prod ν)) at hI
  have hCov := congrArg (fun c : ℝ => (c:ℂ))
    (deformedDyson_crossThreshold_kernelIntegral_eq_covariance ht hx hab).symm
  rw [←integral_complex_ofReal,←Measure.prod_restrict] at hCov
  rw [hCov]
  change (∫ p : ℝ × ℝ,((dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1:ℝ):ℂ) ∂μ)=_
  simp_rw [dysonDeformedKernel_reverseProduct_eq_cycle_productIntegral ht hr hcR hcL hx hInside b]
  rw [integral_const_mul]
  change P^2*(∫ p,∫ q,dysonVarianceCycleSeparatedIntegrand x t b cR cL r (p,q) ∂ν.prod ν ∂μ)=_
  rw [←integral_prod _ hI]
  rfl

theorem deformedDysonCountCovariance_eq_separated_fourPole {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL a b : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (hab : b ≤ a) :
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ∫ q,dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r q
          ∂dysonVarianceContourMeasure := by
  rw [deformedDysonCountCovariance_eq_separated_sixfold ht hr hcR hcL hx hInside hab,
    integral_dysonCovarianceCycleSeparatedIntegrand_eq_fourPole ht hr hcR hcL x hInside hab]

end
end AggarwalHuang
