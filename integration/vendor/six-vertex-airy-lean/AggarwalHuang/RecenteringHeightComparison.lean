import AggarwalHuang.TopBridgeNormalization
import AggarwalHuang.RecenteringBridgeLimit

/-!
# Height comparison for physical-time top bridge blocks
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

set_option maxHeartbeats 650000 in
/-- Monotonicity for normalized top bridge block laws on a physical
interval. Only the lower neighbors on that interval and the two endpoint
vectors enter the order assumptions. -/
theorem avoidanceTopBlock_expectation_compare
    {k m : ℕ} {T : ℝ} (hT : 0 < T) {L U : Ensemble}
    (ha : ∀ i ≤ m, L i (-T) ≤ U i (-T))
    (hb : ∀ i ≤ m, L i T ≤ U i T)
    (hfloor : ∀ t ∈ Icc (-T) T, L (m + 1) t ≤ U (m + 1) t)
    (hL : 0 < blockBridgeMeasure 1 (-T) T 0 m L {Z | AcceptsBlock (-T) T 0 m L Z})
    (hU : 0 < blockBridgeMeasure 1 (-T) T 0 m U {Z | AcceptsBlock (-T) T 0 m U Z})
    (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites)
    (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) (hFm : Monotone F)
    (hFI : ∀ z, F z ∈ Icc 0 1) :
    (∫ Z, F (evalTopBlock hT sites hW Z) ∂(avoidanceBlockMeasure 1 (-T) T 0 m L)) ≤
      ∫ Z, F (evalTopBlock hT sites hW Z) ∂(avoidanceBlockMeasure 1 (-T) T 0 m U) := by
  let σ := Real.sqrt (T - -T)
  have hp : -T < T := (neg_lt_zero.mpr hT).trans hT
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (sub_pos.mpr hp)
  let s (i : Fin k) : Fin (m + 1) × UnitTime :=
    (⟨(sites i).1, Nat.lt_succ_of_le (hW i).1⟩, unitTimeOfInterval (-T) T hp ⟨(sites i).2, (hW i).2⟩)
  let G (z : Fin k → ℝ) := F (fun i => σ * z i)
  have hG : Continuous G := hF.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have hGm : Monotone G := fun z w h => hFm fun i => mul_le_mul_of_nonneg_left (h i) hσ.le
  have hGI : ∀ z, G z ∈ Icc 0 1 := fun z => hFI _
  have he (t : ℝ) (ht : ∀ i ≤ m, L i t ≤ U i t) :
      normalizedEndpoint (-T) T 0 t m L ≤ normalizedEndpoint (-T) T 0 t m U := by
    intro i
    simp only [normalizedEndpoint, sub_zero]
    exact div_le_div_of_nonneg_right (ht i (Nat.le_of_lt_succ i.isLt)) hσ.le
  have hw : normalizedFloor (-T) T 0 m L ≤ normalizedFloor (-T) T 0 m U := by
    intro t
    simp only [normalizedFloor, sub_zero, EReal.coe_le_coe_iff]
    apply div_le_div_of_nonneg_right (hfloor _ ?_) hσ.le
    simp only [physicalTime_apply]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr hp.le) t.property.1]
    · linarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hp.le)]
  let N : Block m → Block m := normalizeTopBlock (-T) T 0
  have hN : Measurable N := (continuous_normalizeTopBlock (-T) T 0 m).measurable
  let μ (V : Ensemble) := independentUnitBridges (normalizedEndpoint (-T) T 0 (-T) m V)
    (normalizedEndpoint (-T) T 0 T m V)
  let E (V : Ensemble) := unitBridgeAvoidanceEvent (n := m + 1) (normalizedFloor (-T) T 0 m V)
    (fun _ => ⊤)
  have hMap (V : Ensemble) : (avoidanceBlockMeasure 1 (-T) T 0 m V).map N =
      ((μ V) (E V))⁻¹ • (μ V).restrict (E V) := by
    ext W hW'
    rw [Measure.map_apply hN hW', Measure.smul_apply, Measure.restrict_apply hW', smul_eq_mul]
    change avoidanceBlockMeasure 1 (-T) T 0 m V (N ⁻¹' W) = ((μ V) (E V))⁻¹ * (μ V) (W ∩ E V)
    rw [avoidanceBlockMeasure_normalized_preimage hp 0 m V hW', div_eq_mul_inv, mul_comm]
  have hEq (Z : Block m) : F (evalTopBlock hT sites hW Z) = G (bridgeSites s (N Z)) := by
    congr 1
    funext i
    change _ = σ * normalizeTopBlock (-T) T 0 Z (s i).1 (s i).2
    rw [normalizeTopBlock_apply, sub_zero, mul_div_cancel₀ _ hσ.ne']
    rfl
  have hI (V : Ensemble) :
      (∫ Z, F (evalTopBlock hT sites hW Z) ∂(avoidanceBlockMeasure 1 (-T) T 0 m V)) =
        (∫ p in E V, G (bridgeSites s p) ∂μ V) / (μ V).real (E V) := by
    simp_rw [hEq]
    have hMeas : Measurable (fun z : Block m => G (bridgeSites s z)) :=
      (hG.comp (continuous_bridgeSites s)).measurable
    rw [← integral_map hN.aemeasurable hMeas.aestronglyMeasurable, hMap, integral_smul_measure]
    rw [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rfl
  rw [hI L, hI U]
  have hPos (V : Ensemble) (hV : 0 < blockBridgeMeasure 1 (-T) T 0 m V
      {Z | AcceptsBlock (-T) T 0 m V Z}) : 0 < (μ V).real (E V) :=
    ENNReal.toReal_pos (normalizedTopBridge_pos hp 0 m V hV).ne' (measure_ne_top _ _)
  apply (div_le_div_iff₀ (hPos L hL) (hPos U hU)).mpr
  have h := unitBridgeAvoidance_expectation_compare (he (-T) ha) (he T hb)
    (continuous_normalizedFloor _ _ _ _ _) (continuous_normalizedFloor _ _ _ _ _)
    (u := fun _ => ⊤) (u' := fun _ => ⊤)
    continuous_const continuous_const hw le_rfl s G hG hGm hGI
  have h' :
      (∫ p in E L, G (bridgeSites s p) ∂μ L) * (μ U).real (E U) ≤
        (μ L).real (E L) * (∫ p in E U, G (bridgeSites s p) ∂μ U) := by
    simpa only [integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter] using h
  simpa only [mul_comm ((μ L).real (E L))] using h'

end

end AggarwalHuang
