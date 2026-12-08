import AggarwalHuang.BridgeWallCut

/-!
# Deterministic transformations of conditioned unit bridges

Adding a common chord moves the two endpoints and the lower wall.
Positive scalar multiplication moves the dimensionless unit law to
a physical bridge segment.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem normalizedRestriction_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) {B : Set Y} (hB : MeasurableSet B) :
    (normalizedRestriction μ (f ⁻¹' B)).map f = normalizedRestriction (μ.map f) B := by
  rw [normalizedRestriction, normalizedRestriction, Measure.map_smul _ hf.aemeasurable, ← Measure.restrict_map hf hB,
    Measure.map_apply hf hB]

def unitBlockChordShift {n : ℕ} (c : UnitPath) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => p i+c

theorem continuous_unitBlockChordShift {n : ℕ} (c : UnitPath) :
    Continuous (unitBlockChordShift (n := n) c) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

theorem independentUnitBridges_map_chordShift {n : ℕ} (x y : Fin n → ℝ) (c d : ℝ) :
    (independentUnitBridges x y).map (unitBlockChordShift (unitChord c d)) =
      independentUnitBridges (fun i => x i+c) (fun i => y i+d) := by
  have hShift (i : Fin n) : AEMeasurable (fun p : UnitPath => p+unitChord c d)
      (brownianUnitBridgeFromTo (x i) (y i)) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  unfold independentUnitBridges unitBlockChordShift
  rw [Measure.pi_map_pi hShift]
  congr 1
  funext i
  unfold brownianUnitBridgeFromTo
  have hMeas (u v : ℝ) : Measurable (fun p : UnitPath => p+unitChord u v) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_map (hMeas c d) (hMeas (x i) (y i))]
  congr 1
  funext p
  ext t
  simp only [Function.comp_apply,ContinuousMap.add_apply,unitChord_apply]
  ring

/-- The conditioned chord-shift identity with a real-valued floor. -/
theorem avoidingUnitBridge_map_chordShift {n : ℕ} (x y : Fin n → ℝ)
    (f : UnitPath) (c d : ℝ) :
    let S := unitBlockChordShift (n := n) (unitChord c d)
    let E (g : UnitPath) := unitBridgeAvoidanceEvent (n := n) (fun t => (g t : EReal)) (fun _ => ⊤)
    (normalizedRestriction (independentUnitBridges x y) (E f)).map S =
      normalizedRestriction (independentUnitBridges (fun i => x i+c) (fun i => y i+d))
        (E (f+unitChord c d)) := by
  intro S E
  have hS := (continuous_unitBlockChordShift (n := n) (unitChord c d)).measurable
  have hE : MeasurableSet (E (f+unitChord c d)) :=
    measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp (f+unitChord c d).continuous) continuous_const
  have hPre : S ⁻¹' E (f+unitChord c d) = E f := by
    ext p
    simp only [S, E, mem_preimage, unitBridgeAvoidanceEvent, unitBlockChordShift, mem_setOf_eq,
      ContinuousMap.add_apply, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true, add_lt_add_iff_right]
  rw [← hPre, normalizedRestriction_map hS _ hE, independentUnitBridges_map_chordShift]

/-- For a cut segment the spatial normalization rescales the entire
lower boundary along with the coordinates. -/
theorem avoidingSegmentBridge_map_scale {n : ℕ} {d : ℝ} (hd : 0 < d)
    (o : ExteriorBridgeFamily n) (f : UnitPath) :
    let c := Real.sqrt d
    let E (g : UnitPath) := unitBridgeAvoidanceEvent (n := n) (fun t => (g t : EReal)) (fun _ => ⊤)
    normalizedRestriction (segmentIndependentBridgeMeasure d o) (E f) =
      (normalizedRestriction
        (independentUnitBridges (segmentEndpointNormalizer c o) (segmentRightEndpointNormalizer c o))
        (E (c⁻¹ • f))).map (scaleBridgeFamily c) := by
  intro c E
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have hE : MeasurableSet (E f) :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_coe_real_ereal.comp f.continuous) continuous_const
  have hPre : scaleBridgeFamily c ⁻¹' E f = E (c⁻¹ • f) := by
    ext p
    simp only [E, mem_preimage, unitBridgeAvoidanceEvent, scaleBridgeFamily, mem_setOf_eq,
      ContinuousMap.smul_apply, smul_eq_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true,
      mul_lt_mul_iff_right₀ hc]
    simp only [inv_mul_eq_div]
    simp only [div_lt_iff₀ hc, mul_comm]
  rw [← hPre, normalizedRestriction_map (continuous_scaleBridgeFamily c).measurable _ hE,
    ← segmentIndependentBridgeMeasure_map_scale hd]

end

end AggarwalHuang
