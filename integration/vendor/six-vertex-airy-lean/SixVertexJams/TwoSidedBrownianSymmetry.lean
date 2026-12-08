import SixVertexJams.TwoSidedBrownianLaw
import SixVertexJams.UnitPathMeasureExt

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Reflection preserves the constructed two-sided Brownian law. -/
theorem twoSidedBrownianMeasure_map_neg :
    twoSidedBrownianMeasure.map (fun f : Probe.ContinuousPath => -f) = twoSidedBrownianMeasure := by
  let g : Probe.ContinuousPath → Probe.ContinuousPath := fun f => -f
  have hg : Measurable g := continuous_neg.measurable
  apply continuousPathMeasure_ext_of_linear_evaluations
  intro I hI t a
  let F (f : Probe.ContinuousPath) := ∑ i, a i * f (t i)
  let G (f : Probe.ContinuousPath) := ∑ i, (-a i) * f (t i)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (continuous_eval_const (t i)).measurable
  change (twoSidedBrownianMeasure.map g).map F = twoSidedBrownianMeasure.map F
  have hFG : F ∘ g = G := by
    funext f
    simp [F, G, g, neg_mul, mul_neg]
  rw [Measure.map_map hF hg, hFG]
  unfold F G
  rw [twoSidedBrownianMeasure_linearCombination_gaussian,
    twoSidedBrownianMeasure_linearCombination_gaussian]
  congr 1
  simp

end SixVertexJams.Brownian
