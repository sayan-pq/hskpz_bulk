import Mathlib.MeasureTheory.Order.Group.Lattice
import SixVertexJams.BrownianBridge
import SixVertexJams.BrownianSupTail

/-!
# Pointwise Gaussian bridge estimates
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory SixVertexJams.Brownian
open scoped ENNReal NNReal

noncomputable section

theorem gaussianReal_abs_tail_of_variance_le_quarter {v : ℝ≥0}
    (hv : (v : ℝ) ≤ 1/4) {R : ℝ} (hR : 0 ≤ R) :
    gaussianReal 0 v {x | R < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * R^2)) := by
  let s := Real.sqrt (v : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (show 0 ≤ (v : ℝ) from v.property)
  have hscale : s ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv.trans_eq (by norm_num)⟩
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => s*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq hs2)
  let E : Set ℝ := {x | R < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hmul : Measurable (fun x : ℝ => s*x) := measurable_const.mul measurable_id
  change gaussianReal 0 v E ≤ _
  rw [← hmap, Measure.map_apply hmul hE]
  have hsub : (fun x : ℝ => s*x) ⁻¹' E ⊆ {x | 2*R < |x|} := by
    intro x hx
    change R < |s*x| at hx
    rw [abs_mul, abs_of_nonneg hs] at hx
    have h := hx.trans_le (mul_le_mul_of_nonneg_right hscale (abs_nonneg _))
    change 2*R < |x|
    linarith only [h]
  have hT := gaussianReal_standard_abs_tail (2*R) (2*R) (by positivity)
  exact (measure_mono hsub).trans (hT.trans_eq (by congr 2; ring))

theorem brownianUnitBridgeMeasure_eval_map (t : UnitTime) :
    brownianUnitBridgeMeasure.map (fun f : UnitPath => f t) =
      gaussianReal 0 ((t : ℝ) * (1 - (t : ℝ))).toNNReal := by
  have h := brownianUnitBridgeMeasure_linearCombination_gaussian
    (fun _ : Fin 1 => t) (fun _ => 1)
  simpa [Fin.sum_univ_one, mul_sub] using h

/-- The worst point variance is 1/4, attained at the midpoint. -/
theorem brownianUnitBridgeMeasure_eval_tail (t : UnitTime) {R : ℝ} (hR : 0 ≤ R) :
    brownianUnitBridgeMeasure {f : UnitPath | R < |f t|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * R^2)) := by
  let E : Set ℝ := {x | R < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  change brownianUnitBridgeMeasure ((fun f : UnitPath => f t) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (continuous_eval_const t).measurable hE,
    brownianUnitBridgeMeasure_eval_map]
  apply gaussianReal_abs_tail_of_variance_le_quarter _ hR
  rw [Real.coe_toNNReal _ (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
  nlinarith only [sq_nonneg ((t:ℝ) - 1/2)]

end

end AggarwalHuang
