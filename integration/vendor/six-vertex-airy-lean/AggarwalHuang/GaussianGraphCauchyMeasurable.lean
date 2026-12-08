import AggarwalHuang.GaussianGraphTwoPoleBounds
import AggarwalHuang.DysonPositiveRadialGraphProductBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Actual graph velocities and Gaussian Cauchy integrals are Borel measurable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem VerticalGraph.measurable_velocity (G : VerticalGraph) : Measurable G.velocity := by
  have hEq : G.velocity=(fun y => derivWithin G.path (Ioi y) y) := by
    funext y
    exact ((G.hasDerivWithinAt_path y).derivWithin (uniqueDiffWithinAt_Ioi y)).symm
  rw [hEq]
  exact measurable_derivWithin_Ioi G.path

theorem VerticalGraph.measurable_gaussian_twoPole_integral (G : VerticalGraph)
    (p : Polynomial ℂ) (t E : ℝ) :
    Measurable (fun (z : ℂ × ℂ) => ∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/
      ((G.path y-z.1)*(G.path y-z.2)))) := by
  let F := gaussianInverseHeatIntegrand p t E
  let K := fun (q : (ℂ × ℂ) × ℝ) => G.velocity q.2*(F (G.path q.2)/
    ((G.path q.2-q.1.1)*(G.path q.2-q.1.2)))
  have hP : Measurable (fun (q : (ℂ × ℂ) × ℝ) => G.path q.2) := G.continuous_path.measurable.comp measurable_snd
  have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand p t E).continuous.measurable
  have hK : Measurable K := (G.measurable_velocity.comp measurable_snd).mul
    ((hF.comp hP).div ((hP.sub (measurable_fst.comp measurable_fst)).mul
      (hP.sub (measurable_snd.comp measurable_fst))))
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_dysonGraphTwoPoleOuterKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G₁ G₂ : VerticalGraph) : Measurable (fun (z : ℂ × ℂ) => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z.1 z.2) := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hFa : Measurable Fa := (differentiable_gaussianInverseHeatIntegrand _ t a).continuous.measurable
  have hFb : Measurable Fb := (differentiable_gaussianInverseHeatIntegrand _ t b).continuous.measurable
  exact ((G₁.measurable_gaussian_twoPole_integral _ t a).mul (G₂.measurable_gaussian_twoPole_integral _ t b)).div
    ((hFb.comp measurable_fst).mul (hFa.comp measurable_snd))

end
end AggarwalHuang
