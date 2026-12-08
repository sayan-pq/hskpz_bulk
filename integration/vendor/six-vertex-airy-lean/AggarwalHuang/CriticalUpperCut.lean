import AggarwalHuang.BridgeGapComparison
import AggarwalHuang.BridgeWallCut
import AggarwalHuang.DysonSquareRootRegularity
import AggarwalHuang.TopBridgeNormalization

/-!
# Conditional upper gap bounds after cutting at an earlier time

The whole-window bridge is normalized to diffusion one on the unit
interval. At the cut we retain the wall and the actual initial profile.
A bound uniform in the good initial data then controls the entire gap
event, with the probability of a bad profile added once.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The normalized cut endpoint converted back to the original height. -/
def physicalCutProfile {m : ℕ} (a b : ℝ) (o : ExteriorBridgeFamily (m+1)) :
    Fin (m+1) → ℝ :=
  fun i => Real.sqrt (b-a)*exteriorLeftEndpoint o i

private theorem continuous_physicalCutProfile (m : ℕ) (a b : ℝ) :
    Continuous (@physicalCutProfile m a b) := by
  apply continuous_pi
  intro i
  have hC : Continuous (fun o : ExteriorBridgeFamily (m+1) => exteriorLeftEndpoint o i) :=
    (continuous_eval_const (x := unitTimeOne)).comp (continuous_fst.comp (continuous_apply i))
  exact continuous_const.mul hC

/-- A bound on the normalized cut kernel propagates to the physical
bridge's gap tail. The hypothesis is pointwise over exterior paths
with positive section acceptance. -/
theorem avoidanceBlockMeasure_cut_gapTail_le {m k : ℕ} (hk : k ≤ m)
    {a b : ℝ} (hab : a < b) (L : Ensemble) {c : UnitTime} (hc : c < unitTimeOne)
    (v : UnitTime) (scale : ℝ) (r : Fin k → ℝ) {Good : Set (Fin (m+1) → ℝ)}
    (hGood : MeasurableSet Good) {q : ℝ≥0∞}
    (hBound : ∀ o ∈ bridgeExteriorAvoidance c unitTimeOne (normalizedFloor a b 0 m L),
      exteriorRightEndpoint o = normalizedEndpoint a b 0 b m L →
      physicalCutProfile a b o ∈ Good →
      let ν := segmentIndependentBridgeMeasure (1-(c:ℝ)) o
      let I := unitBridgeAvoidanceEvent (n := m+1)
        (bridgeCutWall c unitTimeOne hc.le (normalizedFloor a b 0 m L)) (fun _ => ⊤)
      0 < ν I → normalizedRestriction ν I
        (blockGapObservation (scale*Real.sqrt (b-a)) v hk ⁻¹' Ici r) ≤ q) :
    let u := bridgeCutTime c unitTimeOne hc.le v
    avoidanceBlockMeasure 1 a b 0 m L (blockGapObservation scale u hk ⁻¹' Ici r) ≤
      q + avoidanceBlockMeasure 1 a b 0 m L {p | (fun i => p i c) ∉ Good} := by
  intro u
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let W := normalizedFloor a b 0 m L
  let P := independentUnitBridges (normalizedEndpoint a b 0 a m L) (normalizedEndpoint a b 0 b m L)
  let A := unitBridgeAvoidanceEvent (n := m+1) W (fun _ => ⊤)
  let N := normalizeTopBlock a b 0 (m := m)
  let G : Set (ExteriorBridgeFamily (m+1) × Block m) :=
    {z | physicalCutProfile a b z.1 ∈ Good ∧
      z.2 ∈ blockGapObservation (scale*d) v hk ⁻¹' Ici r}
  have hG : MeasurableSet G :=
    ((continuous_physicalCutProfile m a b).measurable.comp measurable_fst hGood).inter
      (measurable_snd (measurable_blockGapObservation _ _ hk measurableSet_Ici))
  have hC := avoidingUnitBridge_cut_event_le_of_ae
    (normalizedEndpoint a b 0 a m L) (normalizedEndpoint a b 0 b m L)
    hc (continuous_normalizedFloor a b 0 m L) hG (q := q) ?_
  · let E : Set (Block m) :=
      {p | (bridgeFamilyExterior c unitTimeOne p, bridgeFamilyInterior c unitTimeOne hc.le p) ∈ G}
    have hE : MeasurableSet E :=
      ((continuous_bridgeFamilyExterior _ _).measurable.prodMk
        (continuous_bridgeFamilyInterior _ _ hc.le).measurable) hG
    have hLeft (p : Block m) (i : Fin (m+1)) :
        physicalCutProfile a b (bridgeFamilyExterior c unitTimeOne (N p)) i = p i c := by
      simp only [physicalCutProfile, exteriorLeftEndpoint, bridgeFamilyExterior, bridgeCutExterior,
        bridgeCutPath, ContinuousMap.comp_apply, bridgeCutTime_one, N, normalizeTopBlock_apply, sub_zero]
      change d * (p i (bridgeCutTime unitTimeZero c c.2.1 unitTimeOne) / d) = p i c
      rw [show p i (bridgeCutTime unitTimeZero c c.2.1 unitTimeOne) = p i c from
        congrArg (p i) (bridgeCutTime_one unitTimeZero c c.2.1)]
      exact mul_div_cancel₀ _ hd.ne'
    have hObs (p : Block m) :
        blockGapObservation (scale*d) v hk (bridgeFamilyInterior c unitTimeOne hc.le (N p)) =
          blockGapObservation scale u hk p := by
      funext j
      simp only [blockGapObservation, bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply,
        N, normalizeTopBlock_apply, sub_zero]
      change (scale*d)*(p _ u/d-p _ u/d) = scale*(p _ u-p _ u)
      field_simp [hd.ne']
    have hSub : (blockGapObservation scale u hk ⁻¹' Ici r) ⊆
        (N ⁻¹' E) ∪ {p | (fun i => p i c) ∉ Good} := by
      intro p hp
      by_cases h : (fun i => p i c) ∈ Good
      · left
        change physicalCutProfile a b (bridgeFamilyExterior c unitTimeOne (N p)) ∈ Good ∧
          blockGapObservation (scale*d) v hk (bridgeFamilyInterior c unitTimeOne hc.le (N p)) ∈ Ici r
        rw [hObs]
        have hEq : physicalCutProfile a b (bridgeFamilyExterior c unitTimeOne (N p)) =
            fun i => p i c := funext (hLeft p)
        exact ⟨hEq ▸ h,hp⟩
      · exact Or.inr h
    have hMass := avoidanceBlockMeasure_normalized_preimage hab 0 m L hE
    change avoidanceBlockMeasure 1 a b 0 m L (N ⁻¹' E) = P (E ∩ A) / P A at hMass
    rw [div_eq_mul_inv, mul_comm, ← Measure.restrict_apply hE, ← smul_eq_mul,
      ← Measure.smul_apply, ← normalizedRestriction] at hMass
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans
      (add_le_add_left (hMass ▸ hC) _))
  · filter_upwards [bridgeFamilyExterior_rightEndpoint_ae
      (normalizedEndpoint a b 0 a m L) (normalizedEndpoint a b 0 b m L) c]
      with o hoRight ho ν I hPos
    by_cases h : physicalCutProfile a b o ∈ Good
    · have hSec : {p | (o,p) ∈ G} = blockGapObservation (scale*d) v hk ⁻¹' Ici r := by
        ext p
        exact and_iff_right h
      rw [hSec]
      exact hBound o ho hoRight h hPos
    · have hSec : {p | (o,p) ∈ G} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun _ hp => h hp.1
      rw [hSec, measure_empty]
      exact zero_le

/-- Good cut data give the normalized empirical distribution required
by the Dyson comparison. -/
def HasCriticalDysonData (m : ℕ) (δ : ℝ) (x : Fin (m+1) → ℝ) : Prop :=
  let N := criticalCount m
  let w (i : Fin (m+1)) := (x i-x (Fin.last m))/N^(2/3:ℝ)-dysonSquareRootCutoff
  (∀ i, ∃ y ∈ squareRootEdgeMeasure.support, |w i-y| ≤ 2*δ) ∧
    ∀ p q : ℝ, p ≤ q →
      |((Finset.univ.filter fun i => w i ∈ Icc p q).card:ℝ)/N -
        squareRootEdgeMeasure.real (Icc p q)| ≤
        2*((3/(2*dysonSquareRootCutoff))*(2*δ)+1/N)

theorem physicalTime_cut_right (a b : ℝ) (c v : UnitTime) :
    physicalTime a b (bridgeCutTime c unitTimeOne c.property.2 v) =
      physicalTime (physicalTime a b c) b v := by
  simp only [physicalTime_apply, bridgeCutTime_coe]
  change a+(b-a)*((c:ℝ)+(1-(c:ℝ))*(v:ℝ)) =
    a+(b-a)*(c:ℝ)+(b-(a+(b-a)*(c:ℝ)))*(v:ℝ)
  ring

/-- The contribution of the bad profile in the upper comparison is the
same `δ` as in (3.17). The Dyson bound is needed only for cut data
satisfying (4.19), uniformly across all such initial configurations. -/
theorem criticalGapTail_le_of_cutDyson_bound {m k : ℕ} (hk : k ≤ m)
    {δ s t : ℝ} (hδ : 0 < δ) {L : Ensemble} (hData : HasCriticalBridgeGeometry m δ L)
    (hScale : s ∈ Icc (-criticalTimeScale m) (criticalTimeScale m))
    (hs : s ∈ Ioo (-criticalRadius m δ) (criticalRight m))
    (ht : t ∈ Icc s (criticalRight m)) (r : Fin k → ℝ) {q : ℝ≥0∞}
    (hBound :
      let a := -criticalRadius m δ
      let b := criticalRight m
      let c := criticalUnitTime a b s
      let v := criticalUnitTime s b t
      ∀ o ∈ bridgeExteriorAvoidance c unitTimeOne (normalizedFloor a b 0 m L),
        exteriorRightEndpoint o = normalizedEndpoint a b 0 b m L →
        HasCriticalDysonData m δ (physicalCutProfile a b o) →
        let ν := segmentIndependentBridgeMeasure (1-(c:ℝ)) o
        let I := unitBridgeAvoidanceEvent (n := m+1)
          (bridgeCutWall c unitTimeOne c.property.2 (normalizedFloor a b 0 m L)) (fun _ => ⊤)
        0 < ν I → normalizedRestriction ν I
          (blockGapObservation (Real.sqrt 2*Real.sqrt (b-a)) v hk ⁻¹' Ici r) ≤ q) :
    criticalGapTail m δ t L r ≤ q + ENNReal.ofReal δ := by
  classical
  let a := -criticalRadius m δ
  let b := criticalRight m
  have hab : a < b := hs.1.trans hs.2
  let c := criticalUnitTime a b s
  let v := criticalUnitTime s b t
  have hcs : physicalTime a b c = s := physicalTime_criticalUnitTime hab ⟨hs.1.le,hs.2.le⟩
  have hc : c < unitTimeOne := by
    refine c.property.2.lt_of_ne ?_
    intro he
    have heq : physicalTime a b c = b := by
      rw [physicalTime_apply,he]
      ring
    exact hs.2.ne (hcs.symm.trans heq)
  have ht' : t ∈ Icc a b := ⟨hs.1.le.trans ht.1,ht.2⟩
  have hTime : bridgeCutTime c unitTimeOne hc.le v = criticalUnitTime a b t := by
    have h := physicalTime_cut_right a b c v
    rw [hcs,show physicalTime s b v = t from physicalTime_criticalUnitTime hs.2 ht,
      ← physicalTime_criticalUnitTime hab ht'] at h
    apply Subtype.ext
    simp only [physicalTime_apply] at h
    exact (mul_right_inj' (sub_ne_zero.mpr hab.ne.symm)).mp (add_left_cancel h)
  let Good : Set (Fin (m+1) → ℝ) :=
    {x | ∀ j, |x j-(L (m+1) s+airyReferenceHeight j.val s-airyReferenceHeight m s)| ≤
      δ*criticalTimeScale m^2}
  have hGood : MeasurableSet Good := by
    have heq : Good = ⋂ j : Fin (m+1),
        {x | |x j-(L (m+1) s+airyReferenceHeight j.val s-airyReferenceHeight m s)| ≤
          δ*criticalTimeScale m^2} := by ext x; simp [Good]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).sub_const _).abs measurable_const
  have hBad : avoidanceBlockMeasure 1 a b 0 m L {p | (fun i => p i c) ∉ Good} ≤
      ENNReal.ofReal δ := hData.2.2.2.2 s hScale
  have hCut := avoidanceBlockMeasure_cut_gapTail_le hk hab L hc v (Real.sqrt 2) r hGood
    (q := q) (by
      intro o ho hoRight hO
      have hProfile : ∀ j, |physicalCutProfile a b o j-
          ((L (m+1) s-airyReferenceHeight m s)+airyReferenceHeight j.val s)| ≤
          δ*criticalTimeScale m^2 := by
        intro j
        have h := hO j
        rw [show L (m+1) s + airyReferenceHeight j.val s - airyReferenceHeight m s =
          L (m+1) s - airyReferenceHeight m s + airyReferenceHeight j.val s by ring] at h
        exact h
      apply hBound o ho hoRight
      simpa only [HasCriticalDysonData, squareRootEdgeMeasure_support] using
        criticalProfile_dyson_empirical_error hδ.le hProfile)
  rw [hTime] at hCut
  rw [criticalGapTail,dif_pos hk]
  exact hCut.trans (add_le_add_right hBad _)


end

end AggarwalHuang
