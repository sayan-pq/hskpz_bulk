import SixVertexJams.KarlinMcGregorKernel

/-!
# Scalar heat-kernel convolution
-/

namespace SixVertexJams.Dyson

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

theorem heatDensity_mul_eq (s t x y z : ℝ) (hs : 0 < s) (ht : 0 < t) :
    heatDensity s (z - x) * heatDensity t (y - z) =
      heatDensity (s + t) (y - x) *
        heatDensity (s * t / (s + t)) (z - (t * x + s * y) / (s + t)) := by
  have hsum : 0 < s + t := add_pos hs ht
  have hv : 0 < s * t / (s + t) := div_pos (mul_pos hs ht) hsum
  unfold heatDensity
  have hc : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) =
      Real.sqrt (2 * Real.pi * (s + t)) * Real.sqrt (2 * Real.pi * (s * t / (s + t))) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * s), ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (s + t))]
    congr 1
    field_simp [hsum.ne']
  have he : -(z - x) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t) =
      -(y - x) ^ 2 / (2 * (s + t)) + -(z - (t * x + s * y) / (s + t)) ^ 2 /
        (2 * (s * t / (s + t))) := by
    field_simp [hs.ne', ht.ne', hsum.ne']
    ring
  calc
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(z - x) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t)) := by
      rw [mul_inv_rev, Real.exp_add]
      ring
    _ = _ := by
      rw [hc, he, mul_inv_rev, Real.exp_add]
      ring

theorem shiftedHeatDensity_eq_pdf {t : ℝ} (ht : 0 ≤ t) (a z : ℝ) :
    heatDensity t (z - a) = gaussianPDFReal a t.toNNReal z := by
  rw [heatDensity, gaussianPDFReal, Real.coe_toNNReal _ ht]

theorem integrable_heatDensity_mul (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun z => heatDensity s (z - x) * heatDensity t (y - z)) volume := by
  have hv : 0 < s * t / (s + t) := div_pos (mul_pos hs ht) (add_pos hs ht)
  simp_rw [heatDensity_mul_eq _ _ _ _ _ hs ht, shiftedHeatDensity_eq_pdf hv.le]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem integral_heatDensity_mul (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫ z, heatDensity s (z - x) * heatDensity t (y - z)) = heatDensity (s + t) (y - x) := by
  have hv : 0 < s * t / (s + t) := div_pos (mul_pos hs ht) (add_pos hs ht)
  have hNN : (s * t / (s + t)).toNNReal ≠ 0 := by
    exact (Real.toNNReal_pos.mpr hv).ne'
  simp_rw [heatDensity_mul_eq _ _ _ _ _ hs ht, shiftedHeatDensity_eq_pdf hv.le]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hNN, mul_one]

end

end SixVertexJams.Dyson
