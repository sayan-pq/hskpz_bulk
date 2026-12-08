import AggarwalHuang.BridgeHeightTailComparison
import SixVertexJams.BrownianGibbs

/-!
# Unit-coordinate form of the Gibbs block

The scale is the square root of the physical duration. A common height
can be subtracted before testing against an ordered reference family.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Dyson SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def normalizeTopBlock (a b c : ℝ) {m : ℕ} (Z : Block m) : Block m :=
  fun i => (Real.sqrt (b-a))⁻¹ • (Z i - ContinuousMap.const UnitTime c)

theorem continuous_normalizeTopBlock (a b c : ℝ) (m : ℕ) :
    Continuous (normalizeTopBlock a b c : Block m → Block m) := by
  apply continuous_pi
  intro i
  change Continuous (fun Z : Block m => (Real.sqrt (b - a))⁻¹ •
    (Z i - ContinuousMap.const UnitTime c))
  have hEval : Continuous (fun Z : Block m => Z i) := continuous_apply i
  exact (hEval.sub continuous_const).const_smul (Real.sqrt (b - a))⁻¹

theorem normalizeTopBlock_apply (a b c : ℝ) {m : ℕ} (Z : Block m) (i : Fin (m+1)) (t : UnitTime) :
    normalizeTopBlock a b c Z i t = (Z i t-c)/Real.sqrt (b-a) := by
  simp only [normalizeTopBlock, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, div_eq_mul_inv]
  ring

def normalizedEndpoint (a b c s : ℝ) (m : ℕ) (L : Ensemble) : Fin (m+1) → ℝ :=
  fun i => (L i s - c) / Real.sqrt (b-a)

def normalizedFloor (a b c : ℝ) (m : ℕ) (L : Ensemble) (t : UnitTime) : EReal :=
  (((L (m+1) (physicalTime a b t) - c) / Real.sqrt (b-a) : ℝ) : EReal)

theorem continuous_normalizedFloor (a b c : ℝ) (m : ℕ) (L : Ensemble) :
    Continuous (normalizedFloor a b c m L) :=
  continuous_coe_real_ereal.comp (((L (m+1)).continuous.comp (physicalTime a b).continuous).sub
    continuous_const |>.div_const _)

theorem blockBridgeMeasure_map_normalizeTopBlock {a b : ℝ} (hab : a < b) (c : ℝ)
    (m : ℕ) (L : Ensemble) :
    (blockBridgeMeasure 1 a b 0 m L).map (normalizeTopBlock a b c) =
      independentUnitBridges (normalizedEndpoint a b c a m L) (normalizedEndpoint a b c b m L) := by
  let x := normalizedEndpoint a b c a m L
  let y := normalizedEndpoint a b c b m L
  let S (i : Fin (m+1)) (p : UnitPath) := p + unitChord (x i) (y i)
  have hS (i : Fin (m+1)) : Measurable (S i) :=
    (continuous_id.add continuous_const).measurable
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hEq : normalizeTopBlock a b c ∘ affineBridgeBlock 1 a b 0 m L =
      fun Z i => S i (Z i) := by
    funext Z i
    ext t
    rw [Function.comp_apply, normalizeTopBlock_apply]
    simp only [affineBridgeBlock, zero_add, one_mul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, unitChord_apply, S, normalizedEndpoint,
      x, y]
    field_simp [hs.ne']
    ring
  rw [blockBridgeMeasure, Measure.map_map (continuous_normalizeTopBlock a b c m).measurable
    (measurable_affineBridgeBlock 1 a b 0 m L), hEq,
    Measure.pi_map_pi (fun i => (hS i).aemeasurable)]
  rfl

theorem acceptsBlock_normalizedTopBlock_iff {a b : ℝ} (hab : a < b) (c : ℝ)
    (m : ℕ) (L : Ensemble) (Z : Block m) :
    AcceptsBlock a b 0 m L Z ↔
      normalizeTopBlock a b c Z ∈ unitBridgeAvoidanceEvent (normalizedFloor a b c m L)
        (fun _ => ⊤) := by
  let Y := normalizeTopBlock a b c Z
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hY (i j : Fin (m+1)) (t : UnitTime) : Y j t < Y i t ↔ Z j t < Z i t := by
    simp only [Y, normalizeTopBlock_apply, div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right]
  have hFloor (i : Fin (m+1)) (t : UnitTime) :
      normalizedFloor a b c m L t < (Y i t : EReal) ↔ L (m+1) (physicalTime a b t) < Z i t := by
    simp only [normalizedFloor, Y, normalizeTopBlock_apply, EReal.coe_lt_coe_iff,
      div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right]
  have ht (i : Fin (m+1)) (t : UnitTime) : (Y i t : EReal) < ⊤ := EReal.coe_lt_top _
  simp only [AcceptsBlock, zero_add, not_lt_zero', false_implies, and_true,
    unitBridgeAvoidanceEvent, mem_setOf_eq]
  change ((∀ j : Fin m, ∀ t, Z j.succ t < Z j.castSucc t) ∧
      (∀ t, L (m+1) (physicalTime a b t) < Z (Fin.last m) t)) ↔
    ∀ t, (∀ i j, i < j → Y j t < Y i t) ∧
      ∀ i, normalizedFloor a b c m L t < (Y i t : EReal) ∧ (Y i t : EReal) < ⊤
  constructor
  · rintro ⟨hOrder,hL⟩ t
    have hAnti : StrictAnti (fun j : Fin (m+1) => Z j t) :=
      Fin.strictAnti_iff_succ_lt.mpr (fun j => hOrder j t)
    refine ⟨fun i j hij => (hY i j t).mpr (hAnti hij), fun i => ?_⟩
    exact ⟨(hFloor i t).mpr ((hL t).trans_le (hAnti.antitone (Fin.le_last i))), ht i t⟩
  · intro h
    refine ⟨fun i t => (hY _ _ t).mp ((h t).1 _ _ (Fin.castSucc_lt_succ (i := i))),
      fun t => (hFloor _ _).mp ((h t).2 _).1⟩

theorem normalizedTopBridge_pos {a b : ℝ} (hab : a < b) (c : ℝ) (m : ℕ)
    (L : Ensemble) (h : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z}) :
    0 < independentUnitBridges (normalizedEndpoint a b c a m L) (normalizedEndpoint a b c b m L)
      (unitBridgeAvoidanceEvent (normalizedFloor a b c m L) (fun _ => ⊤)) := by
  let E := unitBridgeAvoidanceEvent (n := m+1) (normalizedFloor a b c m L) (fun _ => ⊤)
  have hE : MeasurableSet E :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_normalizedFloor a b c m L) continuous_const
  rw [← blockBridgeMeasure_map_normalizeTopBlock hab c m L,
    Measure.map_apply (continuous_normalizeTopBlock a b c m).measurable hE]
  exact h.trans_le (measure_mono fun Z hZ =>
    (acceptsBlock_normalizedTopBlock_iff hab c m L Z).mp hZ)

/-- A normalized block event has the usual ratio of unconditioned
independent bridge masses. -/
theorem avoidanceBlockMeasure_normalized_preimage {a b : ℝ} (hab : a < b) (c : ℝ)
    (m : ℕ) (L : Ensemble) {F : Set (Block m)} (hF : MeasurableSet F) :
    let μ := independentUnitBridges (normalizedEndpoint a b c a m L) (normalizedEndpoint a b c b m L)
    let E := unitBridgeAvoidanceEvent (normalizedFloor a b c m L) (fun _ => ⊤)
    avoidanceBlockMeasure 1 a b 0 m L (normalizeTopBlock a b c ⁻¹' F) = μ (F ∩ E) / μ E := by
  intro μ E
  let A := {Z | AcceptsBlock a b 0 m L Z}
  have he : A = normalizeTopBlock a b c ⁻¹' E :=
    Set.ext fun Z => acceptsBlock_normalizedTopBlock_iff hab c m L Z
  have hn := (continuous_normalizeTopBlock a b c m).measurable
  have hE : MeasurableSet E :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_normalizedFloor a b c m L) continuous_const
  have hμ : (blockBridgeMeasure 1 a b 0 m L).map (normalizeTopBlock a b c) = μ :=
    blockBridgeMeasure_map_normalizeTopBlock hab c m L
  unfold avoidanceBlockMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hn hF)]
  change (blockBridgeMeasure 1 a b 0 m L A)⁻¹ *
    blockBridgeMeasure 1 a b 0 m L (normalizeTopBlock a b c ⁻¹' F ∩ A) = _
  rw [he, ← preimage_inter, ← Measure.map_apply hn (hF.inter hE),
    ← Measure.map_apply hn hE, hμ, div_eq_mul_inv, mul_comm]

end

end AggarwalHuang
