import SixVertexJams.ConditionedBridgeCut

/-!
# The nonintersecting Brownian bridge resampling identity
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

set_option maxHeartbeats 800000 in
private theorem measurable_lintegral_segmentRestricted {n : ℕ} (d : ℝ)
    (G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun o => ∫⁻ f in strictlyOrderedBridges n, G (o, f)
      ∂segmentIndependentBridgeMeasure d o) := by
  let A := strictlyOrderedBridges n
  let R (z : ExteriorBridgeFamily n × BridgeFamily n) := reconstructBridgeInterior z.1 z.2
  let F (z : ExteriorBridgeFamily n × BridgeFamily n) :=
    (R ⁻¹' A).indicator (fun z => G (z.1, R z)) z
  let θ := scaledCenteredBridgeFamily n d
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hR : Measurable R := continuous_reconstructBridgeInterior.measurable
  have hF : Measurable F := (hG.comp (measurable_fst.prodMk hR)).indicator (hR hA)
  have hMap : (fun o => ∫⁻ f in A, G (o, f) ∂segmentIndependentBridgeMeasure d o) =
      (fun o => ∫⁻ r, F (o, r) ∂θ) := by
    funext o
    rw [← lintegral_indicator hA, segmentIndependentBridgeMeasure]
    let k (r : BridgeFamily n) := (o, r)
    have hk : Measurable k := measurable_const.prodMk measurable_id
    have hGo : Measurable (A.indicator (fun f => G (o, f))) :=
      (hG.comp hk).indicator hA
    have hRo : Measurable (reconstructBridgeInterior o) := by
      unfold reconstructBridgeInterior
      apply measurable_pi_lambda
      intro i
      exact measurable_const.add (measurable_pi_apply i)
    rw [lintegral_map hGo hRo]
    rfl
  rw [hMap]
  exact hF.lintegral_prod_right

theorem measurable_segmentAcceptance {n : ℕ} (d : ℝ) :
    Measurable (fun o : ExteriorBridgeFamily n =>
      segmentIndependentBridgeMeasure d o (strictlyOrderedBridges n)) := by
  have h := measurable_lintegral_segmentRestricted d (fun _ : ExteriorBridgeFamily n × BridgeFamily n => 1)
    measurable_const
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using h

theorem measurable_lintegral_segmentNonintersecting {n : ℕ} (d : ℝ)
    (G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun o => ∫⁻ f, G (o, f) ∂segmentNonintersectingBridgeMeasure d o) := by
  simp only [segmentNonintersectingBridgeMeasure, lintegral_smul_measure, smul_eq_mul]
  exact (measurable_segmentAcceptance d).inv.mul (measurable_lintegral_segmentRestricted d G hG)

/-- Given the exterior of a strictly ordered Brownian bridge, the middle
segment is a new nonintersecting bridge with its observed endpoints. -/
theorem nonintersectingUnitBridge_markov_cut {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b)
    (G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p, G (bridgeFamilyExterior a b p, bridgeFamilyInterior a b hab.le p) ∂
      nonintersectingUnitBridgeMeasure x y) =
    (∫⁻ o, ∫⁻ f, G (o, f) ∂segmentNonintersectingBridgeMeasure ((b : ℝ) - a) o
      ∂(nonintersectingUnitBridgeMeasure x y).map (bridgeFamilyExterior a b)) := by
  let A := strictlyOrderedBridges n
  let E := strictlyOrderedExterior n
  let O := @bridgeFamilyExterior n a b
  let Q := nonintersectingUnitBridgeMeasure x y
  let μ := independentUnitBridges x y
  let d := (b : ℝ) - a
  let J (o : ExteriorBridgeFamily n) := ∫⁻ f, G (o, f) ∂segmentNonintersectingBridgeMeasure d o
  have hd : 0 < d := sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)
  have hE := (isOpen_strictlyOrderedExterior n).measurableSet
  have hO : Measurable O := (continuous_bridgeFamilyExterior a b).measurable
  have hJ : Measurable J := measurable_lintegral_segmentNonintersecting d G hG
  change _ = ∫⁻ o, J o ∂Q.map O
  rw [lintegral_map hJ hO]
  have hApply := lintegral_nonintersectingUnitBridgeMeasure_cut x y hab
    (fun p => J p.1) (hJ.comp measurable_fst)
  change (∫⁻ p, J (O p) ∂Q) = _ at hApply
  rw [hApply, lintegral_nonintersectingUnitBridgeMeasure_cut x y hab G hG]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ.map O) hE] with o ho
  have hP := segmentIndependentBridgeMeasure_acceptance_pos hd ho
  have hTop : segmentIndependentBridgeMeasure d o A ≠ ∞ := measure_ne_top _ _
  change (∫⁻ f in A, G (o, f) ∂segmentIndependentBridgeMeasure d o) =
    (∫⁻ _ in A, J o ∂segmentIndependentBridgeMeasure d o)
  rw [lintegral_const, Measure.restrict_apply_univ]
  unfold J segmentNonintersectingBridgeMeasure
  rw [lintegral_smul_measure, smul_eq_mul]
  let Z := segmentIndependentBridgeMeasure d o A
  let I := ∫⁻ f in A, G (o, f) ∂segmentIndependentBridgeMeasure d o
  change I = Z⁻¹ * I * Z
  rw [mul_comm Z⁻¹ I, mul_assoc, ENNReal.inv_mul_cancel hP.ne' hTop, mul_one]

end

end SixVertexJams.Dyson
