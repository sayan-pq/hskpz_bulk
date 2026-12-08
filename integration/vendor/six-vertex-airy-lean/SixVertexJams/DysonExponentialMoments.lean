import SixVertexJams.WeylHeatBounds
import SixVertexJams.DysonMotionMeasure

/-!
# Exponential moments of the normalized chamber kernel

Gaussian decay at the outgoing endpoint absorbs both the squared
Vandermonde and any exponential in the maximum coordinate.
-/

namespace SixVertexJams.Dyson

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

noncomputable section

/-- Exponential integrability of a one-step normalized Dyson law,
also when its incoming endpoint has repeated coordinates. -/
theorem integrable_exp_norm_dysonMotionMeasure {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : Fin n → ℝ => Real.exp (c * ‖z‖))
      (dysonMotionMeasure t x) := by
  let f := chamberHeatDensity t x.val
  have hf : Continuous f :=
    ((continuous_normalizedHeatKernel_endpoints ht).comp (continuous_const.prodMk continuous_id)).mul
      (continuous_vandermonde_det.pow _)
  let ν := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  change Integrable (fun z : Fin n → ℝ => Real.exp (c * ‖z‖))
    (ν.withDensity (ENNReal.ofReal ∘ f))
  rw [integrable_withDensity_iff_integrable_smul'
    (ENNReal.continuous_ofReal.measurable.comp hf.measurable)
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  obtain ⟨D, hD, h⟩ := exists_chamberHeat_exponential_envelope (n := n) ht ‖x.val‖ c hc
  have hInt : Integrable (fun z : Fin n → ℝ => f z * Real.exp (c * ‖z‖)) volume := by
    apply hD.mono' ((hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).aestronglyMeasurable)
    exact ae_of_all _ fun z => h x.val le_rfl z
  apply hInt.restrict.congr
  filter_upwards [ae_chamberHeatDensity_nonneg ht x.val x.property] with z hz
  rw [Function.comp_apply, ENNReal.toReal_ofReal hz, smul_eq_mul]

end

end SixVertexJams.Dyson
