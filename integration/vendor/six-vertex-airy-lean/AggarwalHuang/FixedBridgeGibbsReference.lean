import AggarwalHuang.UnitBridgeProfileComparison
import AggarwalHuang.TallReferencePathComparison

/-!
# A fixed finite bridge compared with a Gibbs reference

On a reference exterior of probability at least one half, endpoint and
lower-wall domination compare whole-path crossing probabilities. The
Gibbs conditional identity then bounds the finite bridge by twice the
unconditional reference probability.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The integrated upper comparison applies directly to a fixed finite
bridge, with either a finite lower wall or an absent lower wall. -/
theorem fixedBridge_upperCrossing_le_gibbsReference
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b) (m : ℕ)
    (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal) (hl : Continuous l)
    (hAccepted : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)))
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m a b] D)
    (hHalf : (1:ℝ≥0∞)/2 ≤ ν D)
    (hX : ∀ Y ∈ D,x ≤ normalizedEndpoint a b 0 a m Y)
    (hY : ∀ Y ∈ D,y ≤ normalizedEndpoint a b 0 b m Y)
    (hWall : ∀ Y ∈ D,l ≤ normalizedFloor a b 0 m Y)
    (i : Fin (m+1)) (g : UnitPath) :
    normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent l (fun _ => ⊤)) (bridgeProfile false i g)ᶜ ≤
      2*ν (extractBlock a b 0 m ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile false i g)ᶜ)) := by
  let F := (bridgeProfile false i g)ᶜ
  let N := normalizeTopBlock (m := m) a b 0
  let P := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent l (fun _ => ⊤))
  let c := P F
  have hF : MeasurableSet F := (measurableSet_bridgeProfile false i g).compl
  have hN : Measurable N := (continuous_normalizeTopBlock a b 0 m).measurable
  have hNF : MeasurableSet (N ⁻¹' F) := hN hF
  have hCompare : ∀ᵐ Y ∂ν.restrict D,c ≤ avoidanceBlockMeasure 1 a b 0 m Y (N ⁻¹' F) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hD),
      ae_restrict_of_ae (hν.2.2 a b 0 m hab).1] with Y hYD hPos
    have hAcc := normalizedTopBridge_pos hab 0 m Y hPos
    have h := normalized_unitBridgeAvoidance_upperCrossing_compare
      (hX Y hYD) (hY Y hYD) hl (continuous_normalizedFloor a b 0 m Y)
      continuous_const continuous_const (hWall Y hYD) le_rfl hAccepted hAcc i g
    change c ≤ (normalizedRestriction
      (independentUnitBridges (normalizedEndpoint a b 0 a m Y) (normalizedEndpoint a b 0 b m Y))
      (unitBridgeAvoidanceEvent (normalizedFloor a b 0 m Y) (fun _ => ⊤))) F at h
    rw [← avoidanceBlockMeasure_map_normalizeTopBlock hab,
      Measure.map_apply hN hF] at h
    exact h
  have hIntegral := lintegral_mono_ae hCompare
  rw [lintegral_const,Measure.restrict_apply_univ,
    ← ((hν.2.2 a b 0 m hab).2 (N ⁻¹' F) hNF).2 D hD] at hIntegral
  have h : c*((1:ℝ≥0∞)/2) ≤ ν (extractBlock a b 0 m ⁻¹' (N ⁻¹' F)) :=
    ((mul_le_mul_right hHalf c).trans hIntegral).trans (measure_mono inter_subset_right)
  change c ≤ _
  calc
    c = (c*((1:ℝ≥0∞)/2))*2 := by
      rw [mul_assoc,one_div,ENNReal.inv_mul_cancel (by norm_num) (by simp),mul_one]
    _ ≤ _ := by rw [mul_comm (2:ℝ≥0∞)]; exact mul_le_mul_left h _

/-- The free ordered bridge is the infinite-lower-wall specialization
of the fixed finite comparison. -/
theorem freeOrderedBridge_upperCrossing_le_gibbsReference
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b) (m : ℕ)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m a b] D)
    (hHalf : (1:ℝ≥0∞)/2 ≤ ν D)
    (hX : ∀ Y ∈ D,x ≤ normalizedEndpoint a b 0 a m Y)
    (hY : ∀ Y ∈ D,y ≤ normalizedEndpoint a b 0 b m Y)
    (i : Fin (m+1)) (g : UnitPath) :
    freeOrderedBridgeMeasure x y (bridgeProfile false i g)ᶜ ≤
      2*ν (extractBlock a b 0 m ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile false i g)ᶜ)) := by
  have hAccepted : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered,freeBridgeOrdered_eq_freeBlockOrdered]
    exact independentUnitBridges_freeBlockOrdered_pos hx hy
  rw [freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
  exact fixedBridge_upperCrossing_le_gibbsReference hν hab m x y (fun _ => ⊥)
    continuous_const hAccepted hD hHalf hX hY (fun _ _ _ => bot_le) i g

end
end AggarwalHuang
