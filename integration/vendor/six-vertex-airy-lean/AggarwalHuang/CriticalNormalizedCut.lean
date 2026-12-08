import AggarwalHuang.BridgeUnitTransforms
import AggarwalHuang.CriticalDysonScaling

/-!
# Normalization of the cut bridge for the Dyson comparison
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Read the lower boundary at physical times in the cut interval. -/
def cutPhysicalFloor (s b : ℝ) (m : ℕ) (L : Ensemble) : UnitPath :=
  (L (m+1)).comp (physicalTime s b)

def cutFloorEvent {n : ℕ} (f : UnitPath) : Set (BridgeFamily n) :=
  unitBridgeAvoidanceEvent (fun v => (f v : EReal)) (fun _ => ⊤)

private theorem measurableSet_cutFloorEvent {n : ℕ} (f : UnitPath) :
    MeasurableSet (cutFloorEvent (n := n) f) :=
  measurableSet_unitBridgeAvoidanceEvent (continuous_coe_real_ereal.comp f.continuous) continuous_const

theorem cutCoordinate_duration {a s b : ℝ} (has : a < s) (hsb : s < b) :
    let c := criticalUnitTime a b s
    1-(c:ℝ) = (b-s)/(b-a) := by
  intro c
  have hab := has.trans hsb
  rw [show (c:ℝ) = (s-a)/(b-a) from criticalUnitTime_coe_of_mem hab ⟨has.le,hsb.le⟩]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- The dimensions of the whole-window normalization and subsequent
cut normalization multiply to the physical cut scale. -/
theorem cutCoordinate_scale {a s b : ℝ} (has : a < s) (hsb : s < b) :
    let c := criticalUnitTime a b s
    Real.sqrt (b-a)*Real.sqrt (1-(c:ℝ)) = Real.sqrt (b-s) := by
  intro c
  have hab := has.trans hsb
  rw [cutCoordinate_duration has hsb, ← Real.sqrt_mul (sub_nonneg.mpr hab.le)]
  congr 1
  field_simp [(sub_pos.mpr hab).ne']

theorem criticalUnitTime_lt_of_mem {a s t b : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    criticalUnitTime a b s < criticalUnitTime a b t := by
  have hab := has.trans_lt (hst.trans_le htb)
  change (criticalUnitTime a b s:ℝ) < (criticalUnitTime a b t:ℝ)
  rw [criticalUnitTime_coe_of_mem hab ⟨has,hst.le.trans htb⟩,
    criticalUnitTime_coe_of_mem hab ⟨has.trans hst.le,htb⟩]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hst _) (sub_pos.mpr hab)

theorem normalizedBridgeCut {m k : ℕ} (hk : k ≤ m)
    {a b : ℝ} (hab : a < b) {c e : UnitTime} (hce : c < e) (L : Ensemble)
    (o : ExteriorBridgeFamily (m+1)) (v : UnitTime) (scale : ℝ) (r : Fin k → ℝ) :
    let s := physicalTime a b c
    let t := physicalTime a b e
    let D := Real.sqrt (b-a)
    let d := Real.sqrt (t-s)
    let I := unitBridgeAvoidanceEvent (n := m+1)
      (bridgeCutWall c e hce.le (normalizedFloor a b 0 m L)) (fun _ => ⊤)
    let P := segmentIndependentBridgeMeasure ((e:ℝ)-(c:ℝ)) o
    let x : Fin (m+1) → ℝ := fun i => physicalCutProfile a b o i/d
    let y : Fin (m+1) → ℝ := fun i => D*exteriorRightEndpoint o i/d
    let Q := independentUnitBridges x y
    let J := cutFloorEvent (n := m+1) (d⁻¹ • cutPhysicalFloor s t m L)
    P I = Q J ∧ normalizedRestriction P I
      (blockGapObservation (scale*D) v hk ⁻¹' Ici r) =
      normalizedRestriction Q J (blockGapObservation (scale*d) v hk ⁻¹' Ici r) := by
  intro s t D d I P x y Q J
  let h := (e:ℝ)-(c:ℝ)
  have hh : 0 < h := sub_pos.mpr hce
  have hD : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hLen : t-s = (b-a)*((e:ℝ)-(c:ℝ)) := by
    simp only [s,t,physicalTime_apply]
    ring
  have hd : 0 < d := Real.sqrt_pos.mpr (hLen ▸ mul_pos (sub_pos.mpr hab) hh)
  have hS : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hMul : D*Real.sqrt h = d := by
    change Real.sqrt (b-a)*Real.sqrt ((e:ℝ)-(c:ℝ)) = Real.sqrt (t-s)
    rw [← Real.sqrt_mul (sub_nonneg.mpr hab.le),hLen]
  let f : UnitPath := D⁻¹ • cutPhysicalFloor s t m L
  have hTime (z : UnitTime) : physicalTime a b (bridgeCutTime c e hce.le z) = physicalTime s t z := by
    simp only [s,t,physicalTime_apply,bridgeCutTime_coe]
    ring
  have hI : I = cutFloorEvent f := by
    have hWall : bridgeCutWall c e hce.le (normalizedFloor a b 0 m L) =
        fun z => (f z : EReal) := by
      funext z
      simp only [bridgeCutWall,Function.comp_apply,normalizedFloor,hTime,
        sub_zero,f,ContinuousMap.smul_apply,smul_eq_mul,cutPhysicalFloor,ContinuousMap.comp_apply,
        div_eq_inv_mul,D]
    simp only [I, hWall, cutFloorEvent]
  have hF : (Real.sqrt h)⁻¹ • f = d⁻¹ • cutPhysicalFloor s t m L := by
    change (Real.sqrt h)⁻¹ • (D⁻¹ • cutPhysicalFloor s t m L) = _
    rw [smul_smul, ← mul_inv_rev, hMul]
  have hx : segmentEndpointNormalizer (Real.sqrt h) o = x := by
    funext i
    change exteriorLeftEndpoint o i/Real.sqrt h = D*exteriorLeftEndpoint o i/d
    rw [← hMul]
    field_simp [hS.ne',hD.ne']
  have hy : segmentRightEndpointNormalizer (Real.sqrt h) o = y := by
    funext i
    change exteriorRightEndpoint o i/Real.sqrt h = D*exteriorRightEndpoint o i/d
    rw [← hMul]
    field_simp [hS.ne',hD.ne']
  have hL : normalizedRestriction P I =
      (normalizedRestriction Q J).map (scaleBridgeFamily (Real.sqrt h)) := by
    rw [hI]
    have h := avoidingSegmentBridge_map_scale hh o f
    dsimp only at h
    simpa only [P, Q, J, cutFloorEvent, hx, hy, hF] using h
  have hPre : scaleBridgeFamily (Real.sqrt h) ⁻¹' I = J := by
    rw [hI]
    change scaleBridgeFamily (Real.sqrt h) ⁻¹' cutFloorEvent f =
      cutFloorEvent (d⁻¹ • cutPhysicalFloor s t m L)
    rw [← hF]
    ext Z
    simp only [cutFloorEvent,mem_preimage,unitBridgeAvoidanceEvent,scaleBridgeFamily,mem_setOf_eq,
      ContinuousMap.smul_apply,smul_eq_mul,EReal.coe_lt_coe_iff,EReal.coe_lt_top,and_true,
      mul_lt_mul_iff_right₀ hS]
    simp only [inv_mul_eq_div]
    simp only [div_lt_iff₀ hS,mul_comm]
  constructor
  · have hMap := segmentIndependentBridgeMeasure_map_scale hh o
    rw [hx,hy] at hMap
    change P = Q.map (scaleBridgeFamily (Real.sqrt h)) at hMap
    rw [hMap, Measure.map_apply (continuous_scaleBridgeFamily _).measurable
      (hI.symm ▸ measurableSet_cutFloorEvent f), hPre]
  · rw [hL,Measure.map_apply (continuous_scaleBridgeFamily _).measurable
      (measurable_blockGapObservation _ _ hk measurableSet_Ici)]
    congr 1
    ext Z
    change blockGapObservation (scale*D) v hk (scaleBridgeFamily (Real.sqrt h) Z) ∈ Ici r ↔
      blockGapObservation (scale*d) v hk Z ∈ Ici r
    have hEq : blockGapObservation (scale*D) v hk (scaleBridgeFamily (Real.sqrt h) Z) =
        blockGapObservation (scale*d) v hk Z := by
      funext j
      simp only [blockGapObservation,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul]
      rw [← hMul]
      ring
    rw [hEq]

theorem criticalNormalizedCut {m k : ℕ} (hk : k ≤ m)
    {a s b : ℝ} (has : a < s) (hsb : s < b) (L : Ensemble)
    (o : ExteriorBridgeFamily (m+1)) (v : UnitTime) (scale : ℝ) (r : Fin k → ℝ) :
    let c := criticalUnitTime a b s
    let D := Real.sqrt (b-a)
    let d := Real.sqrt (b-s)
    let I := unitBridgeAvoidanceEvent (n := m+1)
      (bridgeCutWall c unitTimeOne c.property.2 (normalizedFloor a b 0 m L)) (fun _ => ⊤)
    let P := segmentIndependentBridgeMeasure (1-(c:ℝ)) o
    let x : Fin (m+1) → ℝ := fun i => physicalCutProfile a b o i/d
    let y : Fin (m+1) → ℝ := fun i => D*exteriorRightEndpoint o i/d
    let Q := independentUnitBridges x y
    let J := cutFloorEvent (n := m+1) (d⁻¹ • cutPhysicalFloor s b m L)
    P I = Q J ∧ normalizedRestriction P I
      (blockGapObservation (scale*D) v hk ⁻¹' Ici r) =
      normalizedRestriction Q J (blockGapObservation (scale*d) v hk ⁻¹' Ici r) := by
  have hab := has.trans hsb
  let c := criticalUnitTime a b s
  have hc : c < unitTimeOne := by
    change (c:ℝ) < 1
    rw [show (c:ℝ) = (s-a)/(b-a) from
      criticalUnitTime_coe_of_mem hab ⟨has.le,hsb.le⟩]
    exact (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right hsb _)
  have hs : physicalTime a b c = s := physicalTime_criticalUnitTime hab ⟨has.le,hsb.le⟩
  have hB : physicalTime a b unitTimeOne = b := by
    rw [physicalTime_apply]
    change a+(b-a)*1 = b
    ring
  have h := normalizedBridgeCut hk hab hc L o v scale r
  dsimp only at h
  rw [hs,hB] at h
  exact h

end

end AggarwalHuang
