import AggarwalHuang.VerticalGraphIntegrability
import AggarwalHuang.VerticalContourIntegrationByParts

/-!
# Gaussian second-order pole crossing along a vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

theorem integral_gaussian_verticalGraph_doublePole_sub_eq (γ : VerticalGraph)
    {B M : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume)
    (hM : ∀ a : ℝ, ‖γ.velocity a‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (y c : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) (hc : z.re < c) :
    I*(∫ a : ℝ, gaussianInverseHeatIntegrand p t y (verticalLinePoint c a)/
      (verticalLinePoint c a-z)^2)-
      (∫ a : ℝ, γ.velocity a*(gaussianInverseHeatIntegrand p t y (γ.path a)/(γ.path a-z)^2)) =
        if (γ.path z.im).re < z.re then
          (2*Real.pi*I:ℂ)*deriv (gaussianInverseHeatIntegrand p t y) z else 0 := by
  let R := max B |c|
  have hR : 0 ≤ R := (abs_nonneg c).trans (le_max_right _ _)
  obtain ⟨g,hgi,hNeg,hPos,hBound⟩ :=
    exists_gaussianInverseHeatIntegrand_strip_bound p ht y (-R) R
  apply integral_verticalGraph_doublePole_sub_eq γ hB
    (differentiable_gaussianInverseHeatIntegrand p t y) c z hz hc
    (integrable_gaussianInverseHeatIntegrand_div_vertical p ht y c z hc.ne' 2)
    (γ.integrable_gaussian_div_pole hB hVel hM p ht y z hz 2) hNeg hPos
  intro u hu a
  apply hBound u _ a
  rwa [uIcc_of_le (by linarith : -R ≤ R)]

end

end AggarwalHuang
