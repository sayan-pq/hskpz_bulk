import AggarwalHuang.BridgeHeightComparison
import AggarwalHuang.RecenteringNestedMeasure
import SixVertexJams.ConditionedBridgeCut

/-!
# Cutting an avoiding bridge with a continuous lower wall

The centered interior is independent of the exterior before
conditioning. The avoidance event splits into exterior tests and
the same avoidance test on the restricted wall.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def bridgeCutWall (a b : UnitTime) (hab : a ≤ b) (l : UnitTime → EReal) :
    UnitTime → EReal := l ∘ bridgeCutTime a b hab

theorem continuous_bridgeCutWall {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) :
    Continuous (bridgeCutWall a b hab l) :=
  hl.comp (bridgeCutTime a b hab).continuous

def bridgeExteriorAvoidance {n : ℕ} (a b : UnitTime) (l : UnitTime → EReal) :
    Set (ExteriorBridgeFamily n) :=
  {o |
    (fun i => (o i).1) ∈ unitBridgeAvoidanceEvent (bridgeCutWall unitTimeZero a a.property.1 l) (fun _ => ⊤) ∧
    (fun i => (o i).2) ∈ unitBridgeAvoidanceEvent (bridgeCutWall b unitTimeOne b.property.2 l) (fun _ => ⊤)}

theorem measurableSet_bridgeExteriorAvoidance {n : ℕ} (a b : UnitTime)
    {l : UnitTime → EReal} (hl : Continuous l) :
    MeasurableSet (bridgeExteriorAvoidance (n := n) a b l) :=
  ((measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall a.property.1 hl) continuous_const).preimage
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i))).inter
  ((measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall b.property.2 hl) continuous_const).preimage
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)))

theorem unitBridgeAvoidanceEvent_iff_cut {n : ℕ} {p : BridgeFamily n} {a b : UnitTime}
    (hab : a < b) (l : UnitTime → EReal) :
    p ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤) ↔
      bridgeFamilyExterior a b p ∈ bridgeExteriorAvoidance a b l ∧
      bridgeFamilyInterior a b hab.le p ∈
        unitBridgeAvoidanceEvent (bridgeCutWall a b hab.le l) (fun _ => ⊤) := by
  constructor
  · intro hp
    exact ⟨⟨fun t => hp (bridgeCutTime unitTimeZero a _ t),
      fun t => hp (bridgeCutTime b unitTimeOne _ t)⟩,
      fun t => hp (bridgeCutTime a b hab.le t)⟩
  · rintro ⟨⟨hLeft,hRight⟩,hInside⟩ t
    by_cases hLa : t < a
    · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq unitTimeZero a t
        (lt_of_le_of_lt t.property.1 hLa) t.property.1 hLa.le
      simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply,
        bridgeCutWall, Function.comp_apply, hs] using hLeft s
    · by_cases hRb : b < t
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq b unitTimeOne t
          (lt_of_lt_of_le hRb t.property.2) hRb.le t.property.2
        simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply,
          bridgeCutWall, Function.comp_apply, hs] using hRight s
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq a b t hab (le_of_not_gt hLa) (le_of_not_gt hRb)
        simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply,
          bridgeCutWall, Function.comp_apply, hs] using hInside s

/-- The cut exterior and residual of an avoiding bridge have a product
law restricted to the exterior and interior acceptance tests. -/
theorem avoidingUnitBridge_cut_law {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l) :
    let O := bridgeFamilyExterior (n := n) a b
    let R := bridgeFamilyResidual (n := n) a b hab.le
    let P := independentUnitBridges x y
    let E := unitBridgeAvoidanceEvent (n := n) l (fun _ => ⊤)
    let D := bridgeExteriorAvoidance (n := n) a b l
    let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (fun _ => ⊤)
    let Q := (P.map O).prod (scaledCenteredBridgeFamily n ((b:ℝ)-a))
    let W : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
      {z | z.1 ∈ D ∧ reconstructBridgeInterior z.1 z.2 ∈ I}
    (normalizedRestriction P E).map (fun p => (O p,R p)) = normalizedRestriction Q W := by
  intro O R P E D I Q W
  let F (p : BridgeFamily n) := (O p,R p)
  have hF : Measurable F :=
    (continuous_bridgeFamilyExterior _ _).measurable.prodMk
      (continuous_bridgeFamilyResidual _ _ hab.le).measurable
  have hQ : P.map F = Q := independentUnitBridges_cut_law x y a b hab.le
  have hW : MeasurableSet W :=
    (measurable_fst (measurableSet_bridgeExteriorAvoidance a b hl)).inter
      (continuous_reconstructBridgeInterior.measurable
        (measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall hab.le hl) continuous_const))
  have hE : E = F ⁻¹' W := by
    ext p
    have hp := unitBridgeAvoidanceEvent_iff_cut (p := p) hab l
    rw [bridgeFamilyInterior_eq_reconstruct] at hp
    exact hp
  change (normalizedRestriction P E).map F = _
  rw [normalizedRestriction, normalizedRestriction, Measure.map_smul _ hF.aemeasurable, hE,
    ← Measure.restrict_map hF hW, ← Measure.map_apply hF hW, hQ]

set_option maxHeartbeats 800000 in
/-- A bound on each cut section bounds the corresponding event in
the avoiding bridge. The event can depend on the cut endpoints. -/
theorem avoidingUnitBridge_cut_event_le_of_ae {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l)
    {G : Set (ExteriorBridgeFamily n × BridgeFamily n)} (hG : MeasurableSet G)
    {q : ℝ≥0∞}
    (hBound : ∀ᵐ o ∂((independentUnitBridges x y).map (bridgeFamilyExterior a b)),
      o ∈ bridgeExteriorAvoidance a b l →
      let ν := segmentIndependentBridgeMeasure ((b:ℝ)-a) o
      let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (fun _ => ⊤)
      0 < ν I → normalizedRestriction ν I {p | (o,p) ∈ G} ≤ q) :
    let μ := independentUnitBridges x y
    let E := unitBridgeAvoidanceEvent (n := n) l (fun _ => ⊤)
    normalizedRestriction μ E
      {p | (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p) ∈ G} ≤ q := by
  intro μ E
  let O := bridgeFamilyExterior (n := n) a b
  let R := bridgeFamilyResidual (n := n) a b hab.le
  let ρ := μ.map O
  let θ := scaledCenteredBridgeFamily n ((b:ℝ)-a)
  let Q := ρ.prod θ
  let D := bridgeExteriorAvoidance (n := n) a b l
  let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (fun _ => ⊤)
  let W : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
    {z | z.1 ∈ D ∧ reconstructBridgeInterior z.1 z.2 ∈ I}
  let H (z : ExteriorBridgeFamily n × BridgeFamily n) :=
    (z.1,reconstructBridgeInterior z.1 z.2)
  let F (p : BridgeFamily n) := (O p,R p)
  have hH : Measurable H := measurable_fst.prodMk continuous_reconstructBridgeInterior.measurable
  have hF : Measurable F :=
    (continuous_bridgeFamilyExterior _ _).measurable.prodMk
      (continuous_bridgeFamilyResidual _ _ hab.le).measurable
  have hD := measurableSet_bridgeExteriorAvoidance (n := n) a b hl
  have hI := measurableSet_unitBridgeAvoidanceEvent (n := n) (continuous_bridgeCutWall hab.le hl)
    (continuous_const (y := (⊤ : EReal)))
  have hW : MeasurableSet W :=
    (measurable_fst hD).inter (continuous_reconstructBridgeInterior.measurable hI)
  have hGpre : MeasurableSet (H ⁻¹' G) := hH hG
  have hPre : {p | (O p,bridgeFamilyInterior a b hab.le p) ∈ G} = F ⁻¹' (H ⁻¹' G) := by
    ext p
    change (O p,bridgeFamilyInterior a b hab.le p) ∈ G ↔
      (O p,reconstructBridgeInterior (O p) (R p)) ∈ G
    rw [bridgeFamilyInterior_eq_reconstruct]
  have hSec : ∀ᵐ o ∂ρ,
      θ ((fun r => (o,r)) ⁻¹' (H ⁻¹' G ∩ W)) ≤ q * θ ((fun r => (o,r)) ⁻¹' W) := by
    filter_upwards [hBound] with o hBoundO
    by_cases hOD : o ∈ D
    · let J : Set (BridgeFamily n) := {p | (o,p) ∈ G}
      let ν := segmentIndependentBridgeMeasure ((b:ℝ)-a) o
      have hJ : MeasurableSet J := measurable_prodMk_left hG
      have hRec : Measurable (reconstructBridgeInterior o) := by
        unfold reconstructBridgeInterior
        apply measurable_pi_lambda
        intro i
        exact measurable_const.add (measurable_pi_apply i)
      have hEqW : (fun r => (o,r)) ⁻¹' W = reconstructBridgeInterior o ⁻¹' I := by
        ext r
        change (o ∈ D ∧ reconstructBridgeInterior o r ∈ I) ↔ _
        exact and_iff_right hOD
      have hEqG : (fun r => (o,r)) ⁻¹' (H ⁻¹' G ∩ W) =
          reconstructBridgeInterior o ⁻¹' (J ∩ I) := by
        ext r
        change ((o,reconstructBridgeInterior o r) ∈ G ∧
          (o ∈ D ∧ reconstructBridgeInterior o r ∈ I)) ↔ _
        simp only [hOD, true_and, mem_preimage, mem_inter_iff, J, mem_setOf_eq]
      rw [hEqW, hEqG, ← Measure.map_apply hRec hI, ← Measure.map_apply hRec (hJ.inter hI)]
      change ν (J ∩ I) ≤ q*ν I
      by_cases hP : 0 < ν I
      · apply (ENNReal.div_le_iff hP.ne' (measure_ne_top _ _)).mp
        have hh := hBoundO hOD hP
        change normalizedRestriction ν I J ≤ q at hh
        rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hJ,
          mul_comm, ← div_eq_mul_inv] at hh
        exact hh
      · have hZero := nonpos_iff_eq_zero.mp (le_of_not_gt hP)
        exact (measure_mono_null inter_subset_right hZero).le.trans zero_le
    · have he : (fun r => (o,r)) ⁻¹' (H ⁻¹' G ∩ W) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro r hr
        exact hOD hr.2.1
      rw [he,measure_empty]
      exact zero_le
  change normalizedRestriction μ E {p | (O p,bridgeFamilyInterior a b hab.le p) ∈ G} ≤ q
  rw [hPre, ← Measure.map_apply hF hGpre]
  have hCut : (normalizedRestriction μ E).map F = normalizedRestriction Q W :=
    avoidingUnitBridge_cut_law x y hab hl
  rw [hCut, normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hGpre]
  have hProd : Q (H ⁻¹' G ∩ W) ≤ q*Q W := by
    change ρ.prod θ (H ⁻¹' G ∩ W) ≤ q*(ρ.prod θ) W
    rw [Measure.prod_apply (hGpre.inter hW), Measure.prod_apply hW,
      ← lintegral_const_mul q (measurable_measure_prodMk_left hW)]
    exact lintegral_mono_ae hSec
  calc
    _ ≤ (Q W)⁻¹*(q*Q W) := mul_le_mul_right hProd _
    _ = q*normalizedRestriction Q W univ := by
      rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      ac_rfl
    _ ≤ q*1 := mul_le_mul_right (normalizedRestriction_univ_le_one Q W) q
    _ = q := mul_one q

/-- A bound valid on every compatible cut exterior gives a bound for the
corresponding event in the full bridge. -/
theorem avoidingUnitBridge_cut_event_le {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l)
    {G : Set (ExteriorBridgeFamily n × BridgeFamily n)} (hG : MeasurableSet G)
    {q : ℝ≥0∞}
    (hBound : ∀ o ∈ bridgeExteriorAvoidance a b l,
      let ν := segmentIndependentBridgeMeasure ((b:ℝ)-a) o
      let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (fun _ => ⊤)
      0 < ν I → normalizedRestriction ν I {p | (o,p) ∈ G} ≤ q) :
    let μ := independentUnitBridges x y
    let E := unitBridgeAvoidanceEvent (n := n) l (fun _ => ⊤)
    normalizedRestriction μ E
      {p | (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p) ∈ G} ≤ q :=
  avoidingUnitBridge_cut_event_le_of_ae x y hab hl hG (ae_of_all _ hBound)

/-- Cutting at the original right endpoint retains its deterministic value. -/
theorem bridgeFamilyExterior_rightEndpoint_ae {n : ℕ} (x y : Fin n → ℝ) (a : UnitTime) :
    ∀ᵐ o ∂((independentUnitBridges x y).map (bridgeFamilyExterior a unitTimeOne)),
      exteriorRightEndpoint o = y := by
  have hC : Continuous (exteriorRightEndpoint (n := n)) := by
    apply continuous_pi
    intro i
    exact (continuous_eval_const (x := unitTimeZero)).comp (continuous_snd.comp (continuous_apply i))
  apply (ae_map_iff (continuous_bridgeFamilyExterior a unitTimeOne).measurable.aemeasurable
    (measurableSet_eq_fun hC.measurable measurable_const)).mpr
  filter_upwards [independentUnitBridges_endpoints_ae x y] with p hp
  funext i
  change p i (bridgeCutTime unitTimeOne unitTimeOne le_rfl unitTimeZero) = y i
  rw [bridgeCutTime_zero]
  exact congrFun hp.2 i


end

end AggarwalHuang
