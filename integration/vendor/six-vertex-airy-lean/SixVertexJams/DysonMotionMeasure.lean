import SixVertexJams.DysonBridgeMarginal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace SixVertexJams.Dyson

open Set MeasureTheory Matrix
open scoped ENNReal

noncomputable section

/-- The normalized Dyson heat density on the strict chamber. -/
def chamberHeatDensity {n : ℕ} (t : ℝ) (x z : Fin n → ℝ) : ℝ :=
  normalizedHeatKernel t x z * (Matrix.vandermonde z).det ^ 2

/-- Transition measure of the normalized heat kernel at a weakly ordered initial point. -/
def dysonMotionMeasure {n : ℕ} (t : ℝ) (x : closedChamber n) : Measure (Fin n → ℝ) :=
  (volume.restrict (strictChamber n)).withDensity (fun z => ENNReal.ofReal (chamberHeatDensity t x.val z))

theorem measurable_chamberHeatDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    Measurable (chamberHeatDensity t x) :=
  (((continuous_normalizedHeatKernel_endpoints ht).comp (continuous_const.prodMk continuous_id)).mul
    (continuous_vandermonde_det.pow _)).measurable

theorem ae_chamberHeatDensity_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : Monotone x) :
    ∀ᵐ z ∂(volume.restrict (strictChamber n)), 0 ≤ chamberHeatDensity t x z := by
  have h : ∀ᵐ z ∂(volume.restrict (strictChamber n)), z ∈ strictChamber n :=
    ae_restrict_mem (isOpen_strictChamber n).measurableSet
  exact h.mono fun z hz =>
    mul_nonneg (normalizedHeatKernel_pos_of_monotone ht hx (show StrictMono z from hz).monotone).le (sq_nonneg _)

theorem integral_dysonMotionMeasure {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (f : (Fin n → ℝ) → ℝ) :
    (∫ z, f z ∂dysonMotionMeasure t x) = ∫ z in strictChamber n, chamberHeatDensity t x.val z * f z := by
  have hd : Measurable (fun z => ENNReal.ofReal (chamberHeatDensity t x.val z)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_chamberHeatDensity ht x.val)
  rw [dysonMotionMeasure, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_chamberHeatDensity_nonneg ht x.val x.property] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

theorem ae_mem_strictChamber_dysonMotionMeasure {n : ℕ} (t : ℝ) (x : closedChamber n) :
    ∀ᵐ z ∂dysonMotionMeasure t x, z ∈ strictChamber n :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (isOpen_strictChamber n).measurableSet)

end

end SixVertexJams.Dyson
