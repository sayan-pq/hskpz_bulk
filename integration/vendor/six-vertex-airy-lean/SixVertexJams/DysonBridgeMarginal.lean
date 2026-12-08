import SixVertexJams.KarlinMcGregorPositive
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Interior marginals from the closed-chamber heat kernel

This gives the normalized intermediate-time measure for all endpoint
vectors, with weak continuity in the endpoints and support in the
strict chamber.
-/

namespace SixVertexJams.Dyson

open Matrix Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

noncomputable section

/-- The chamber with collisions allowed at the endpoints. -/
def closedChamber (n : ℕ) : Set (Fin n → ℝ) := {x | Monotone x}

private def chamberVolume (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)

private def intermediateHeatWeight {n : ℕ} (s t : ℝ) (x y z : Fin n → ℝ) : ℝ :=
  normalizedHeatKernel s x z * normalizedHeatKernel t z y * (Matrix.vandermonde z).det ^ 2

private theorem continuous_intermediateHeatWeight {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : Fin n → ℝ) : Continuous (intermediateHeatWeight s t x y) := by
  unfold intermediateHeatWeight
  exact (((continuous_normalizedHeatKernel_endpoints hs).comp (continuous_const.prodMk continuous_id)).mul
    ((continuous_normalizedHeatKernel_endpoints ht).comp (continuous_id.prodMk continuous_const))).mul
    (continuous_vandermonde_det.pow _)

private theorem ae_intermediateHeatWeight_nonneg {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : closedChamber n) :
    ∀ᵐ z ∂chamberVolume n, 0 ≤ intermediateHeatWeight s t x.val y.val z := by
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
  have hz' : Monotone z := (show StrictMono z from hz).monotone
  exact mul_nonneg (mul_nonneg (normalizedHeatKernel_nonneg hs _ _ x.property hz')
    (normalizedHeatKernel_nonneg ht _ _ hz' y.property)) (sq_nonneg _)

private theorem integrable_intermediateHeatWeight {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Fin n → ℝ) : Integrable (intermediateHeatWeight s t x y) (chamberVolume n) := by
  obtain ⟨D, hD, hBound⟩ := kernelProduct_integrable_bound (n := n) hs ht (max ‖x‖ ‖y‖)
  have hD' : Integrable D (chamberVolume n) := hD.restrict
  exact hD'.mono' (continuous_intermediateHeatWeight hs ht x y).measurable.aestronglyMeasurable
    (ae_of_all _ (hBound x y (le_max_left _ _) (le_max_right _ _)))

/-- The intermediate-time density for a bridge of duration `s + t`. -/
def dysonBridgeMarginalMeasure {n : ℕ} (s t : ℝ) (x y : closedChamber n) : Measure (Fin n → ℝ) :=
  (chamberVolume n).withDensity (fun z => ENNReal.ofReal
    (intermediateHeatWeight s t x.val y.val z / normalizedHeatKernel (s + t) x.val y.val))

theorem dysonBridgeMarginalMeasure_isProbabilityMeasure {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : closedChamber n) : IsProbabilityMeasure (dysonBridgeMarginalMeasure s t x y) := by
  let q := normalizedHeatKernel (s + t) x.val y.val
  have hq : 0 < q := normalizedHeatKernel_pos_of_monotone (add_pos hs ht) x.property y.property
  have hG := ae_intermediateHeatWeight_nonneg hs ht x y
  have hG' : ∀ᵐ z ∂chamberVolume n, 0 ≤ intermediateHeatWeight s t x.val y.val z / q :=
    hG.mono (fun _ h => div_nonneg h hq.le)
  have hI := (integrable_intermediateHeatWeight hs ht x.val y.val).div_const q
  constructor
  rw [dysonBridgeMarginalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI hG', integral_div]
  have he : (∫ z, intermediateHeatWeight s t x.val y.val z ∂chamberVolume n) = q :=
    normalizedHeatKernel_semigroup hs ht x.property y.property
  rw [he, div_self hq.ne', ENNReal.ofReal_one]

/-- The intermediate-time probability measure for the closed Weyl chamber. -/
def dysonBridgeMarginalLaw {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : closedChamber n) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨dysonBridgeMarginalMeasure s t x y, dysonBridgeMarginalMeasure_isProbabilityMeasure hs ht x y⟩

theorem dysonBridgeMarginalMeasure_strict_ae {n : ℕ} (s t : ℝ) (x y : closedChamber n) :
    ∀ᵐ z ∂dysonBridgeMarginalMeasure s t x y, StrictMono z := by
  rw [ae_iff]
  change dysonBridgeMarginalMeasure s t x y (strictChamber n)ᶜ = 0
  rw [dysonBridgeMarginalMeasure, withDensity_apply _ (isOpen_strictChamber n).measurableSet.compl]
  unfold chamberVolume
  rw [Measure.restrict_restrict (isOpen_strictChamber n).measurableSet.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private theorem integral_dysonBridgeMarginal {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : closedChamber n) (f : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ z, f z ∂dysonBridgeMarginalMeasure s t x y) =
      (∫ z, intermediateHeatWeight s t x.val y.val z * f z ∂chamberVolume n) /
         normalizedHeatKernel (s + t) x.val y.val := by
  let q := normalizedHeatKernel (s + t) x.val y.val
  have hq : 0 < q := normalizedHeatKernel_pos_of_monotone (add_pos hs ht) x.property y.property
  have hC : Continuous (fun z => intermediateHeatWeight s t x.val y.val z / q) :=
    (continuous_intermediateHeatWeight hs ht _ _).div_const _
  rw [dysonBridgeMarginalMeasure, integral_withDensity_eq_integral_toReal_smul
    hC.measurable.ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_intermediateHeatWeight_nonneg hs ht x y] with z hz
  change (ENNReal.ofReal (intermediateHeatWeight s t x.val y.val z / q)).toReal • f z =
    (intermediateHeatWeight s t x.val y.val z * f z) / q
  rw [ENNReal.toReal_ofReal (div_nonneg hz hq.le), smul_eq_mul]
  ring

/-- The intermediate-time law varies continuously on the entire closed
endpoint chamber. -/
theorem continuous_dysonBridgeMarginalLaw {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    Continuous (fun z : closedChamber n × closedChamber n => dysonBridgeMarginalLaw hs ht z.1 z.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro Z z hZ
  let x (k : ℕ) := (Z k).1
  let y (k : ℕ) := (Z k).2
  let x₀ := z.1
  let y₀ := z.2
  have hX : Tendsto (fun k => (x k).val) atTop (𝓝 x₀.val) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hZ
  have hY : Tendsto (fun k => (y k).val) atTop (𝓝 y₀.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hZ
  let R := max ‖x₀.val‖ ‖y₀.val‖ + 1
  obtain ⟨D, hD, hBound⟩ := kernelProduct_integrable_bound (n := n) hs ht R
  have hX' : ∀ᶠ k in atTop, ‖(x k).val‖ ≤ R := by
    have h := hX.norm
    exact h (Iic_mem_nhds (show ‖x₀.val‖ < R by
      exact (le_max_left _ _).trans_lt (by unfold R; linarith)))
  have hY' : ∀ᶠ k in atTop, ‖(y k).val‖ ≤ R := by
    have h := hY.norm
    exact h (Iic_mem_nhds (show ‖y₀.val‖ < R by
      exact (le_max_right _ _).trans_lt (by unfold R; linarith)))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hEval (k : ℕ) : (∫ p, f p ∂(dysonBridgeMarginalLaw hs ht (x k) (y k)).toMeasure) =
      (∫ p, intermediateHeatWeight s t (x k).val (y k).val p * f p ∂chamberVolume n) /
        normalizedHeatKernel (s + t) (x k).val (y k).val :=
    integral_dysonBridgeMarginal hs ht (x k) (y k) f
  have hEval₀ : (∫ p, f p ∂(dysonBridgeMarginalLaw hs ht x₀ y₀).toMeasure) =
      (∫ p, intermediateHeatWeight s t x₀.val y₀.val p * f p ∂chamberVolume n) /
        normalizedHeatKernel (s + t) x₀.val y₀.val :=
    integral_dysonBridgeMarginal hs ht x₀ y₀ f
  have hI : Tendsto (fun k => ∫ p, intermediateHeatWeight s t (x k).val (y k).val p * f p ∂chamberVolume n)
      atTop (𝓝 (∫ p, intermediateHeatWeight s t x₀.val y₀.val p * f p ∂chamberVolume n)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => D p * ‖f‖)
    · exact Eventually.of_forall fun k =>
        ((continuous_intermediateHeatWeight hs ht _ _).mul f.continuous).measurable.aestronglyMeasurable
    · filter_upwards [hX', hY'] with k hx hy
      apply ae_of_all
      intro p
      rw [norm_mul]
      have hB := hBound _ _ hx hy p
      exact mul_le_mul hB (f.norm_coe_le_norm p) (norm_nonneg _) ((norm_nonneg _).trans hB)
    · exact (hD.mul_const ‖f‖).restrict
    · apply ae_of_all
      intro p
      have hx := tendsto_normalizedHeatKernel_endpoints hs hX (tendsto_const_nhds (x := p))
      have hy := tendsto_normalizedHeatKernel_endpoints ht (tendsto_const_nhds (x := p)) hY
      exact ((hx.mul hy).mul_const ((Matrix.vandermonde p).det ^ 2)).mul_const (f p)
  have hD' := tendsto_normalizedHeatKernel_endpoints (add_pos hs ht) hX hY
  have hPos := normalizedHeatKernel_pos_of_monotone (add_pos hs ht) x₀.property y₀.property
  rw [hEval₀]
  exact (hI.div hD' hPos.ne').congr (fun k => (hEval k).symm)

end

end SixVertexJams.Dyson
