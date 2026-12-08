import AggarwalHuang.FixedBridgeGibbsReference

/-!
# Whole-path lower crossings compared with a Gibbs reference

A fixed finite bridge above the reference exterior has at most twice
the reference probability of a whole-path lower crossing.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem fixedBridge_lowerCrossing_le_gibbsReference
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b) (m : ℕ)
    (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal) (hl : Continuous l)
    (hAccepted : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)))
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m a b] D)
    (hHalf : (1:ℝ≥0∞)/2 ≤ ν D)
    (hX : ∀ Y ∈ D,normalizedEndpoint a b 0 a m Y ≤ x)
    (hY : ∀ Y ∈ D,normalizedEndpoint a b 0 b m Y ≤ y)
    (hWall : ∀ Y ∈ D,normalizedFloor a b 0 m Y ≤ l)
    (i : Fin (m+1)) (g : UnitPath) :
    normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent l (fun _ => ⊤)) (bridgeProfile true i g)ᶜ ≤
      2*ν (extractBlock a b 0 m ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile true i g)ᶜ)) := by
  let F := (bridgeProfile true i g)ᶜ
  let N := normalizeTopBlock (m := m) a b 0
  let P := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent l (fun _ => ⊤))
  let c := P F
  have hF : MeasurableSet F := (measurableSet_bridgeProfile true i g).compl
  have hN : Measurable N := (continuous_normalizeTopBlock a b 0 m).measurable
  have hNF : MeasurableSet (N ⁻¹' F) := hN hF
  have hCompare : ∀ᵐ Y ∂ν.restrict D,c ≤ avoidanceBlockMeasure 1 a b 0 m Y (N ⁻¹' F) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hD),
      ae_restrict_of_ae (hν.2.2 a b 0 m hab).1] with Y hYD hPos
    have hAcc := normalizedTopBridge_pos hab 0 m Y hPos
    have hTrue := (normalized_unitBridgeAvoidance_profile_compare
      (hX Y hYD) (hY Y hYD) (continuous_normalizedFloor a b 0 m Y) hl
      continuous_const continuous_const (hWall Y hYD) le_rfl hAcc hAccepted i g).1
    haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAccepted
    haveI : IsProbabilityMeasure (normalizedRestriction
      (independentUnitBridges (normalizedEndpoint a b 0 a m Y) (normalizedEndpoint a b 0 b m Y))
      (unitBridgeAvoidanceEvent (normalizedFloor a b 0 m Y) (fun _ => ⊤))) :=
        normalizedRestriction_isProbability _ hAcc
    have h : c ≤ (normalizedRestriction
      (independentUnitBridges (normalizedEndpoint a b 0 a m Y) (normalizedEndpoint a b 0 b m Y))
      (unitBridgeAvoidanceEvent (normalizedFloor a b 0 m Y) (fun _ => ⊤))) F := by
      change P (bridgeProfile true i g)ᶜ ≤ _
      rw [measure_compl (measurableSet_bridgeProfile true i g) (measure_ne_top _ _),
        measure_compl (measurableSet_bridgeProfile true i g) (measure_ne_top _ _),measure_univ,measure_univ]
      exact tsub_le_tsub_left hTrue 1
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


end
end AggarwalHuang
