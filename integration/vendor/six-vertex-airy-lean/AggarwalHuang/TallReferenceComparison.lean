import AggarwalHuang.BridgeHeightTailComparison
import AggarwalHuang.TopBridgeNormalization

/-!
# Comparing to a Gibbs reference on a good exterior event

The variance-one monotonicity applies to each pair of accepted
conditional laws. The integrated Gibbs identity for the reference
then controls the target tail by the unconditional reference tail.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- Domination of the endpoints and the entire lower wall. -/
def TallBridgeExteriorLE (a b : ℝ) (m : ℕ) (X Y : Ensemble) : Prop :=
  (∀ i < m+1, X i a ≤ Y i a ∧ X i b ≤ Y i b) ∧
  (∀ t : UnitTime, X (m+1) (physicalTime a b t) ≤ Y (m+1) (physicalTime a b t))

theorem avoidanceBlockMeasure_upperTail_compare
    {a b : ℝ} (hab : a < b) (m : ℕ) {X Y : Ensemble}
    (hDom : TallBridgeExteriorLE a b m X Y)
    (hX : 0 < blockBridgeMeasure 1 a b 0 m X {Z | AcceptsBlock a b 0 m X Z})
    (hY : 0 < blockBridgeMeasure 1 a b 0 m Y {Z | AcceptsBlock a b 0 m Y Z})
    (i : Fin (m+1)) (t : UnitTime) (z : ℝ) :
    avoidanceBlockMeasure 1 a b 0 m X {p | z ≤ p i t} ≤
      avoidanceBlockMeasure 1 a b 0 m Y {p | z ≤ p i t} := by
  let s := Real.sqrt (b-a)
  have hs : 0 < s := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  let E : Set (Block m) := {p | z/s ≤ p i t}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply i))
  have hPre : normalizeTopBlock a b 0 ⁻¹' E = {p : Block m | z ≤ p i t} := by
    ext p
    change z/s ≤ normalizeTopBlock a b 0 p i t ↔ z ≤ p i t
    rw [normalizeTopBlock_apply,sub_zero,div_le_div_iff_of_pos_right hs]
  have ha : normalizedEndpoint a b 0 a m X ≤ normalizedEndpoint a b 0 a m Y := by
    intro j
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hDom.1 j j.isLt).1 0) hs.le
  have hb : normalizedEndpoint a b 0 b m X ≤ normalizedEndpoint a b 0 b m Y := by
    intro j
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hDom.1 j j.isLt).2 0) hs.le
  have hWall : normalizedFloor a b 0 m X ≤ normalizedFloor a b 0 m Y := by
    intro q
    exact EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_right (hDom.2 q) 0) hs.le)
  rw [← hPre,avoidanceBlockMeasure_normalized_preimage hab 0 m X hE,
    avoidanceBlockMeasure_normalized_preimage hab 0 m Y hE]
  exact unitBridgeAvoidance_upperTail_compare ha hb
    (continuous_normalizedFloor a b 0 m X) (continuous_normalizedFloor a b 0 m Y)
    continuous_const continuous_const hWall (fun _ => le_rfl) i t (z/s)
    (normalizedTopBridge_pos hab 0 m X hX) (normalizedTopBridge_pos hab 0 m Y hY)

/-- A fixed Gibbs block dominated on an exterior event of probability
at least one half has upper tails bounded by twice the reference tails. -/
theorem avoidanceBlockMeasure_upperTail_le_reference
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b) (m : ℕ)
    {X : Ensemble} (hX : 0 < blockBridgeMeasure 1 a b 0 m X {Z | AcceptsBlock a b 0 m X Z})
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m a b] D)
    (hDP : (1:ℝ≥0∞)/2 ≤ ν D) (hDom : ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y)
    (i : Fin (m+1)) (t : UnitTime) (z : ℝ) :
    avoidanceBlockMeasure 1 a b 0 m X {p | z ≤ p i t} ≤
      2*ν {Y | z ≤ Y i.val (physicalTime a b t)} := by
  let E : Set (Block m) := {p | z ≤ p i t}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply i))
  let α := avoidanceBlockMeasure 1 a b 0 m X E
  have hInt : α*ν D ≤ ν {Y | z ≤ Y i.val (physicalTime a b t)} := by
    have hGood : ∀ᵐ Y ∂ν.restrict D, α ≤ avoidanceBlockMeasure 1 a b 0 m Y E := by
      filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hD),
        ae_restrict_of_ae (hν.2.2 a b 0 m hab).1] with Y hY hPos
      exact avoidanceBlockMeasure_upperTail_compare hab m (hDom Y hY) hX hPos i t z
    have hEq := ((hν.2.2 a b 0 m hab).2 E hE).2 D hD
    have hLin := lintegral_mono_ae (μ := ν.restrict D) hGood
    rw [lintegral_const,Measure.restrict_apply_univ,← hEq] at hLin
    refine hLin.trans (measure_mono ?_)
    rintro Y ⟨_,hY⟩
    simpa only [mem_preimage,E,mem_setOf_eq,extractBlock,zero_add,ContinuousMap.comp_apply] using hY
  have h := (mul_le_mul_right hDP α).trans hInt
  calc
    α = (α*((1:ℝ≥0∞)/2))*2 := by
      rw [mul_assoc,one_div,ENNReal.inv_mul_cancel (by norm_num) (by simp),mul_one]
    _ ≤ _ := by rw [mul_comm (2:ℝ≥0∞)]; exact mul_le_mul_left h _

/-- The corresponding comparison after also disintegrating the
original law on its good exterior. -/
theorem gibbs_restricted_upperTail_le_reference
    {μ ν : Measure Ensemble} [IsProbabilityMeasure μ]
    (hμ : HasBrownianGibbs 1 μ) (hν : HasBrownianGibbs 1 ν)
    {a b : ℝ} (hab : a < b) (m : ℕ) {E D : Set Ensemble}
    (hEM : MeasurableSet[exteriorSigma 0 m a b] E)
    (hDM : MeasurableSet[exteriorSigma 0 m a b] D)
    (hDP : (1:ℝ≥0∞)/2 ≤ ν D)
    (hDom : ∀ X ∈ E, ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y)
    (i : Fin (m+1)) (t : UnitTime) (z : ℝ) :
    μ (E ∩ {X | z ≤ X i.val (physicalTime a b t)}) ≤
      2*ν {Y | z ≤ Y i.val (physicalTime a b t)} := by
  let V : Set (Block m) := {p | z ≤ p i t}
  have hV : MeasurableSet V := measurableSet_le measurable_const
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply i))
  have hEV : E ∩ {X | z ≤ X i.val (physicalTime a b t)} =
      E ∩ extractBlock a b 0 m ⁻¹' V := by
    ext X
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,extractBlock,zero_add,
      ContinuousMap.comp_apply,V]
  rw [hEV,((hμ.2.2 a b 0 m hab).2 V hV).2 E hEM]
  have hBound : ∀ᵐ X ∂μ.restrict E, avoidanceBlockMeasure 1 a b 0 m X V ≤
      2*ν {Y | z ≤ Y i.val (physicalTime a b t)} := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hEM),
      ae_restrict_of_ae (hμ.2.2 a b 0 m hab).1] with X hX hPos
    exact avoidanceBlockMeasure_upperTail_le_reference hν hab m hPos hDM hDP (hDom X hX) i t z
  refine (lintegral_mono_ae hBound).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

end

end AggarwalHuang
