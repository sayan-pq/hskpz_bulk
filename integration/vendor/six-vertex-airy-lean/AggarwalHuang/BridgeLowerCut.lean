import AggarwalHuang.BridgeSectionBottomTail
import AggarwalHuang.CriticalNormalizedCut

/-!
# Lower gap bounds under an interior time cut
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- A sectionwise lower probability bound transfers through the
conditioned time cut. -/
theorem le_avoidingUnitBridge_cut_event_of_ae {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l)
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)))
    {G : Set (ExteriorBridgeFamily n × BridgeFamily n)} (hG : MeasurableSet G)
    {q : ℝ≥0∞} (hq : q ≤ 1)
    (hBound : ∀ᵐ o ∂((independentUnitBridges x y).map (bridgeFamilyExterior a b)),
      o ∈ bridgeExteriorAvoidance a b l →
      let ν := segmentIndependentBridgeMeasure ((b:ℝ)-a) o
      let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (fun _ => ⊤)
      0 < ν I → q ≤ normalizedRestriction ν I {p | (o,p) ∈ G}) :
    q ≤ normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
      {p | (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p) ∈ G} := by
  let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
  let E : Set (BridgeFamily n) :=
    {p | (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p) ∈ G}
  letI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hP
  have hE : MeasurableSet E :=
    ((continuous_bridgeFamilyExterior a b).measurable.prodMk
      (continuous_bridgeFamilyInterior a b hab.le).measurable) hG
  have h := avoidingUnitBridge_cut_event_le_of_ae x y hab hl hG.compl (q := 1-q) (by
    filter_upwards [hBound] with o ho hD
    intro ν I hPos
    letI := normalizedRestriction_isProbability ν hPos
    have hM : MeasurableSet {p | (o,p) ∈ G} := measurable_prodMk_left hG
    have hC : {p | (o,p) ∈ Gᶜ} = {p | (o,p) ∈ G}ᶜ := rfl
    rw [hC,prob_compl_eq_one_sub hM]
    exact tsub_le_tsub_left (ho hD hPos) _)
  change P Eᶜ ≤ 1-q at h
  rw [prob_compl_eq_one_sub hE] at h
  have h' := tsub_le_tsub_left h (1:ℝ≥0∞)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hq,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := P))] at h'
  exact h'

/-- Sectionwise lower gap bounds in a normalized subinterval give a
lower bound for the physical bridge across the entire window. -/
theorem le_avoidanceBlockMeasure_cut_gapTail {m k : ℕ} (hk : k ≤ m)
    {a b : ℝ} (hab : a < b) (L : Ensemble)
    (hPos : 0 < blockBridgeMeasure 1 a b 0 m L {p | AcceptsBlock a b 0 m L p})
    {c e : UnitTime} (hce : c < e) (v : UnitTime) (scale : ℝ) (r : Fin k → ℝ)
    {q : ℝ≥0∞} (hq : q ≤ 1)
    (hBound : ∀ o ∈ bridgeExteriorAvoidance c e (normalizedFloor a b 0 m L),
      let ν := segmentIndependentBridgeMeasure ((e:ℝ)-c) o
      let I := unitBridgeAvoidanceEvent (n := m+1)
        (bridgeCutWall c e hce.le (normalizedFloor a b 0 m L)) (fun _ => ⊤)
      0 < ν I → q ≤ normalizedRestriction ν I
        (blockGapObservation (scale*Real.sqrt (b-a)) v hk ⁻¹' Ici r)) :
    q ≤ avoidanceBlockMeasure 1 a b 0 m L
      (blockGapObservation scale (bridgeCutTime c e hce.le v) hk ⁻¹' Ici r) := by
  let D := Real.sqrt (b-a)
  let N := normalizeTopBlock a b 0 (m := m)
  let x := normalizedEndpoint a b 0 a m L
  let y := normalizedEndpoint a b 0 b m L
  let l := normalizedFloor a b 0 m L
  let I := unitBridgeAvoidanceEvent (n := m+1) l (fun _ => ⊤)
  let E := blockGapObservation (scale*D) v hk ⁻¹' Ici r
  let G : Set (ExteriorBridgeFamily (m+1) × Block m) := Prod.snd ⁻¹' E
  let H : Set (Block m) := bridgeFamilyInterior c e hce.le ⁻¹' E
  let u := bridgeCutTime c e hce.le v
  have hD : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hE : MeasurableSet E := measurable_blockGapObservation _ _ hk measurableSet_Ici
  have hH : MeasurableSet H := (continuous_bridgeFamilyInterior _ _ _).measurable hE
  have h := le_avoidingUnitBridge_cut_event_of_ae x y hce (continuous_normalizedFloor a b 0 m L)
    (normalizedTopBridge_pos hab 0 m L hPos) (measurable_snd hE) hq (ae_of_all _ hBound)
  change q ≤ normalizedRestriction (independentUnitBridges x y) I H at h
  have hEq : N ⁻¹' H = blockGapObservation scale u hk ⁻¹' Ici r := by
    ext p
    change blockGapObservation (scale*D) v hk (bridgeFamilyInterior c e hce.le (N p)) ∈ Ici r ↔ _
    have hObs : blockGapObservation (scale*D) v hk (bridgeFamilyInterior c e hce.le (N p)) =
        blockGapObservation scale u hk p := by
      funext j
      simp only [blockGapObservation,bridgeFamilyInterior,bridgeCutPath,ContinuousMap.comp_apply,
        N,normalizeTopBlock_apply,sub_zero]
      change (scale*D)*(p _ u/D-p _ u/D) = scale*(p _ u-p _ u)
      field_simp [hD.ne']
    rw [hObs]
    rfl
  have hMass := avoidanceBlockMeasure_normalized_preimage hab 0 m L hH
  dsimp only at hMass
  rw [hEq,← normalizedRestriction_apply_ratio _ _ hH] at hMass
  exact hMass.symm ▸ h

end

end AggarwalHuang
