import AggarwalHuang.VerticalGraphIntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the simple-pole graph remainder
-/

namespace AggarwalHuang

open Complex MeasureTheory

noncomputable section

def gaussianGraphSimplePoleRemainder (γ : VerticalGraph) (p : Polynomial ℂ) (t y : ℝ)
    (z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand p t y
  (F z)⁻¹*∫ a : ℝ, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))

theorem measurable_gaussianGraphSimplePoleRemainder (γ : VerticalGraph)
    (hVel : Measurable γ.velocity) (p : Polynomial ℂ) (t y : ℝ) :
    Measurable (gaussianGraphSimplePoleRemainder γ p t y) := by
  let F := gaussianInverseHeatIntegrand p t y
  let K (q : ℂ × ℝ) := γ.velocity q.2*(deriv F (γ.path q.2)/(γ.path q.2-q.1))
  have hP : Measurable (fun q : ℂ × ℝ => γ.path q.2) := γ.continuous_path.measurable.comp measurable_snd
  have hDF : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv p t y).measurable
  have hK : Measurable K :=
    (hVel.comp measurable_snd).mul ((hDF.comp hP).div (hP.sub measurable_fst))
  have hIntegral : StronglyMeasurable (fun z : ℂ => ∫ a : ℝ, K (z,a)) :=
    hK.stronglyMeasurable.integral_prod_right'
  have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand p t y).continuous.measurable
  exact hF.inv.mul hIntegral.measurable

theorem measurable_gaussianGraphSimplePoleRemainder_measure (γ : VerticalGraph)
    (hVel : Measurable γ.velocity) (p : Polynomial ℂ) (t y : ℝ) (μ : Measure ℝ) [SFinite μ] :
    let F := gaussianInverseHeatIntegrand p t y
    Measurable (fun z : ℂ => (F z)⁻¹*∫ a : ℝ,
      γ.velocity a*(deriv F (γ.path a)/(γ.path a-z)) ∂μ) := by
  intro F
  let K (q : ℂ × ℝ) := γ.velocity q.2*(deriv F (γ.path q.2)/(γ.path q.2-q.1))
  have hP : Measurable (fun q : ℂ × ℝ => γ.path q.2) := γ.continuous_path.measurable.comp measurable_snd
  have hDF : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv p t y).measurable
  have hK : Measurable K :=
    (hVel.comp measurable_snd).mul ((hDF.comp hP).div (hP.sub measurable_fst))
  have hIntegral : StronglyMeasurable (fun z : ℂ => ∫ a : ℝ, K (z,a) ∂μ) :=
    hK.stronglyMeasurable.integral_prod_right'
  have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand p t y).continuous.measurable
  exact hF.inv.mul hIntegral.measurable

end
end AggarwalHuang
