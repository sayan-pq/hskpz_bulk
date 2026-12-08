import AggarwalHuang.ExponentialQuadrantLogIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Nonnegative finite rectangles are bounded by their positive quadrant -/

namespace AggarwalHuang

open Set MeasureTheory

theorem intervalIntegral_le_positive_integral_of_nonneg
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hInt : Integrable f positiveExponentialMeasure) (hNonneg : ∀ q,0 ≤ f q) :
    (∫ q in a..b,f q) ≤ ∫ q,f q ∂positiveExponentialMeasure := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hInt (Filter.Eventually.of_forall hNonneg)
    (Filter.Eventually.of_forall fun q hq => lt_of_le_of_lt ha hq.1)

theorem integral_integral_le_positive_quadrant_of_nonneg
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    {f : ℝ × ℝ → ℝ}
    (hInt : Integrable f (positiveExponentialMeasure.prod positiveExponentialMeasure))
    (hNonneg : ∀ p,0 ≤ f p) :
    (∫ q in a..b,∫ r in c..d,f (q,r)) ≤
      ∫ p,f p ∂positiveExponentialMeasure.prod positiveExponentialMeasure := by
  have hA : Ioc a b ⊆ Ioi (0:ℝ) := fun _ hq => lt_of_le_of_lt ha hq.1
  have hC : Ioc c d ⊆ Ioi (0:ℝ) := fun _ hr => lt_of_le_of_lt hc hr.1
  have hμ : ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ≤
      positiveExponentialMeasure.prod positiveExponentialMeasure := by
    unfold positiveExponentialMeasure
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono hA hC) le_rfl
  have hI := hInt.mono_measure hμ
  have h := integral_mono_measure hμ (Filter.Eventually.of_forall hNonneg) hInt
  rw [integral_prod f hI] at h
  simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd] using h

end AggarwalHuang
