import SixVertexJams.BrownianBridge
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gaussian endpoint weighting

For a unit normal endpoint and an independent remaining increment of
variance (1-t), weighting by the endpoint likelihood gives the
shifted normal of mean (sqrt t, b) and variance (1-t).
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- Endpoint likelihood for observing the final value `b` after the
fraction `t` of a unit Brownian interval. The argument is the unscaled
unit motion's endpoint. -/
def gaussianPrefixLikelihood (t b z : ℝ) : ℝ :=
  gaussianPDFReal 0 (1 - t).toNNReal (b - Real.sqrt t * z) / gaussianPDFReal 0 1 b

theorem gaussianPrefixLikelihood_nonneg (t b z : ℝ) :
    0 ≤ gaussianPrefixLikelihood t b z :=
  div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

theorem measurable_gaussianPrefixLikelihood (t b : ℝ) :
    Measurable (gaussianPrefixLikelihood t b) := by
  unfold gaussianPrefixLikelihood
  exact ((measurable_gaussianPDFReal _ _).comp
    (measurable_const.sub (measurable_id.const_mul _))).div_const _

theorem gaussianPrefixLikelihood_complete_square {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (b z : ℝ) :
    gaussianPDFReal 0 1 z * gaussianPrefixLikelihood t b z =
      gaussianPDFReal (Real.sqrt t * b) (1 - t).toNNReal z := by
  let V : ℝ := 1 - t
  let r := Real.sqrt t
  have hV : 0 < V := sub_pos.mpr ht₁
  have hr : r ^ 2 = t := Real.sq_sqrt ht₀
  have hAlg : -(z ^ 2) * V - (b - r * z) ^ 2 + b ^ 2 * V = -(z - r * b) ^ 2 := by
    dsimp only [V]
    linear_combination (b ^ 2 - z ^ 2) * hr
  have hexp : -(z ^ 2) / 2 + -(b - r * z) ^ 2 / (2 * V) - (-(b ^ 2) / 2) =
      -(z - r * b) ^ 2 / (2 * V) := by
    calc
      _ = (-(z ^ 2) * V - (b - r * z) ^ 2 + b ^ 2 * V) / (2 * V) := by
        field_simp [hV.ne']
        ring
      _ = _ := by rw [hAlg]
  simp only [gaussianPrefixLikelihood, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht₁.le)]
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  let D := (Real.sqrt (2 * Real.pi * V))⁻¹
  have hC : C ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  change (C * Real.exp (-(z ^ 2) / 2)) *
    (D * Real.exp (-(b - r * z) ^ 2 / (2 * V)) / (C * Real.exp (-(b ^ 2) / 2))) =
      D * Real.exp (-(z - r * b) ^ 2 / (2 * V))
  rw [← hexp, Real.exp_sub, Real.exp_add]
  field_simp [hC, Real.exp_ne_zero]

/-- The weighted standard normal is itself the exact conditional endpoint
normal. The normalizing constant is included in the weight. -/
theorem weighted_gaussianPrefix_endpoint {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (b : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (gaussianPrefixLikelihood t b z)) =
      gaussianReal (Real.sqrt t * b) (1 - t).toNNReal := by
  have hv : (1 - t).toNNReal ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (sub_pos.mpr ht₁)).ne'
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      ((measurable_gaussianPrefixLikelihood t b).ennreal_ofReal)]
  congr 1
  funext z
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPrefixLikelihood_complete_square ht₀ ht₁]

/-- Tilting by a measurable function of a mapped variable commutes with
that pushforward. -/
theorem map_withDensity_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) {F : Ω → E} (hF : Measurable F) {w : E → ℝ≥0∞}
    (hw : Measurable w) :
    (μ.withDensity (w ∘ F)).map F = (μ.map F).withDensity w := by
  ext1 s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    setLIntegral_map hs hw hF]
  rfl

end

end SixVertexJams.Brownian
