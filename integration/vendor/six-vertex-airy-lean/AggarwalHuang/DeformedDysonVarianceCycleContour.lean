import AggarwalHuang.DysonVarianceCycleProduct
import AggarwalHuang.DeformedDysonVarianceIntegral
import AggarwalHuang.DysonVarianceCyclePhysicalIntegral

/-!
# The actual deformed count variance as an absolutely convergent cycle

The genuine cross-threshold kernel identity, the two-sided kernel
formula and the verified six-variable majorant give an exact contour
representation with every product integration justified.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem deformedDysonCountVariance_eq_separated_sixfold {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (s : ℝ) :
    (deformedDysonCountVariance t x s:ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ∫ q,dysonVarianceCycleSeparatedIntegrand x t s cR cL r q
          ∂dysonVarianceCycleSeparatedMeasure s := by
  let ν := (volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2*Real.pi)))
  let μ := ((volume : Measure ℝ).restrict (Ioi s)).prod (volume.restrict (Iic s))
  let P := (((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)
  have hI := integrable_dysonVarianceCycleSeparatedIntegrand ht hr hcR hcL x hInside s
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t s cR cL r) (μ.prod (ν.prod ν)) at hI
  have hVar := congrArg (fun a : ℝ => (a:ℂ)) (deformedDysonCountVariance_eq_crossProductIntegral ht hx s)
  rw [←integral_complex_ofReal,←Measure.prod_restrict] at hVar
  rw [hVar]
  change (∫ p : ℝ × ℝ,((dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1:ℝ):ℂ) ∂μ)=_
  simp_rw [dysonDeformedKernel_reverseProduct_eq_cycle_productIntegral ht hr hcR hcL hx hInside s]
  rw [integral_const_mul]
  change P^2*(∫ p,∫ q,dysonVarianceCycleSeparatedIntegrand x t s cR cL r (p,q) ∂ν.prod ν ∂μ)=_
  rw [←integral_prod _ hI]
  rfl

theorem deformedDysonCountVariance_eq_separated_fourPole {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (s : ℝ) :
    (deformedDysonCountVariance t x s:ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ∫ q,dysonVarianceCycleFourPoleIntegrand x t s cR cL r q
          ∂dysonVarianceContourMeasure := by
  rw [deformedDysonCountVariance_eq_separated_sixfold ht hr hcR hcL hx hInside s,
    integral_dysonVarianceCycleSeparatedIntegrand_eq_fourPole ht hr hcR hcL x hInside s]

end
end AggarwalHuang
