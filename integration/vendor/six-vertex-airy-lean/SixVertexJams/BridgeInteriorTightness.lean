import AHPortCompat
import SixVertexJams.ConditionedBridgeMarkov
import SixVertexJams.BridgeSnapshotTightness
import SixVertexJams.CompactConditionedDraws

/-!
# Tightness of actual ordered Brownian bridges on interior intervals
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

private def exteriorWithEndpoints {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) : ExteriorBridgeFamily n :=
  fun i => (ContinuousMap.const UnitTime (z.1 i), ContinuousMap.const UnitTime (z.2 i))

private theorem continuous_exteriorWithEndpoints {n : ℕ} :
    Continuous (@exteriorWithEndpoints n) :=
  continuous_pi fun i =>
    (ContinuousMap.continuous_const'.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (ContinuousMap.continuous_const'.comp ((continuous_apply i).comp continuous_snd))

private theorem segmentIndependent_eq_endpoints {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    segmentIndependentBridgeMeasure d o =
      segmentIndependentBridgeMeasure d
        (exteriorWithEndpoints (exteriorLeftEndpoint o, exteriorRightEndpoint o)) := by
  rfl

private theorem segmentNonintersecting_eq_endpoints {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    segmentNonintersectingBridgeMeasure d o =
      segmentNonintersectingBridgeMeasure d
        (exteriorWithEndpoints (exteriorLeftEndpoint o, exteriorRightEndpoint o)) := by
  rfl

set_option maxHeartbeats 900000 in
/-- For compact separated endpoint sets there are common compact sets of strictly
ordered paths for the conditioned middle segment. -/
theorem exists_compact_segmentNonintersectingBridgeMeasure {n : ℕ} {d : ℝ} (hd : 0 < d)
    {K L : Set (Fin n → ℝ)} (hK : IsCompact K) (hL : IsCompact L)
    (hKs : K ⊆ strictChamber n) (hLs : L ⊆ strictChamber n)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : Set (BridgeFamily n), IsCompact C ∧ C ⊆ strictlyOrderedBridges n ∧
      ∀ o : ExteriorBridgeFamily n, exteriorLeftEndpoint o ∈ K → exteriorRightEndpoint o ∈ L →
        segmentNonintersectingBridgeMeasure d o Cᶜ ≤ ε := by
  let c := Real.sqrt d
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  let F (z : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgeFamily n) :=
    reconstructBridgeInterior (exteriorWithEndpoints z.1) z.2
  let A := strictlyOrderedBridges n
  let θ := scaledCenteredBridgeFamily n d
  let scale (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
    (fun i => z.1 i / c, fun i => z.2 i / c)
  let Z (z : (Fin n → ℝ) × (Fin n → ℝ)) := ENNReal.ofReal (orderedHeatRatio 1 (scale z).1 (scale z).2)
  have hF : Continuous F := continuous_reconstructBridgeInterior.comp
    ((continuous_exteriorWithEndpoints.comp continuous_fst).prodMk continuous_snd)
  have hSc : Continuous scale :=
    (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).div_const _).prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).div_const _)
  have hZ : Continuous Z := ENNReal.continuous_ofReal.comp (continuous_orderedHeatRatio_at_one.comp hSc)
  have hOut (z : (Fin n → ℝ) × (Fin n → ℝ)) (hz : z ∈ K ×ˢ L) :
      exteriorWithEndpoints z ∈ strictlyOrderedExterior n :=
    ⟨fun _ => hKs hz.1, fun _ => hLs hz.2⟩
  have hMass (z : (Fin n → ℝ) × (Fin n → ℝ)) (hz : z ∈ K ×ˢ L) :
      Z z = (θ.map (fun r => F (z, r))) A := by
    have hu : StrictMono (scale z).1 := fun _ _ h => div_lt_div_of_pos_right (hKs hz.1 h) hc
    have hv : StrictMono (scale z).2 := fun _ _ h => div_lt_div_of_pos_right (hLs hz.2 h) hc
    change Z z = segmentIndependentBridgeMeasure d (exteriorWithEndpoints z) A
    rw [segmentIndependentBridgeMeasure_map_scale hd,
      Measure.map_apply (continuous_scaleBridgeFamily _).measurable (isOpen_strictlyOrderedBridges n).measurableSet]
    have hPre : scaleBridgeFamily c ⁻¹' A = A := scaleBridgeFamily_preimage_order hc
    change Z z = independentUnitBridges (scale z).1 (scale z).2 (scaleBridgeFamily c ⁻¹' A)
    rw [hPre, independentUnitBridges_nonintersection hu hv]
  have hPos (z : (Fin n → ℝ) × (Fin n → ℝ)) (hz : z ∈ K ×ˢ L) : 0 < Z z := by
    rw [hMass z hz]
    change 0 < segmentIndependentBridgeMeasure d (exteriorWithEndpoints z) A
    exact segmentIndependentBridgeMeasure_acceptance_pos hd (hOut z hz)
  haveI : IsProbabilityMeasure θ := inferInstanceAs (IsProbabilityMeasure (scaledCenteredBridgeFamily n d))
  obtain ⟨C, hC, hCA, hTail⟩ := exists_compact_conditionedDraws θ F hF
    (isOpen_strictlyOrderedBridges n) (hK.prod hL) Z hZ hMass hPos hε hε₁
  refine ⟨C, hC, hCA, ?_⟩
  intro o ho₁ ho₂
  let z := (exteriorLeftEndpoint o, exteriorRightEndpoint o)
  have hz : z ∈ K ×ˢ L := ⟨ho₁, ho₂⟩
  rw [segmentNonintersecting_eq_endpoints, segmentNonintersectingBridgeMeasure]
  change (((θ.map (fun r => F (z, r))) A)⁻¹ • (θ.map (fun r => F (z, r))).restrict A) Cᶜ ≤ ε
  rw [← hMass z hz]
  exact hTail z hz

private theorem observeExterior_left {n : ℕ} (a b : UnitTime) (p : BridgeFamily n) :
    exteriorLeftEndpoint (bridgeFamilyExterior a b p) = observeBridgeFamily a p := by
  funext i
  change p i (bridgeCutTime unitTimeZero a (show unitTimeZero ≤ a from a.2.1) unitTimeOne) = p i a
  rw [bridgeCutTime_one]

private theorem observeExterior_right {n : ℕ} (a b : UnitTime) (p : BridgeFamily n) :
    exteriorRightEndpoint (bridgeFamilyExterior a b p) = observeBridgeFamily b p := by
  funext i
  change p i (bridgeCutTime b unitTimeOne (show b ≤ unitTimeOne from b.2.2) unitTimeZero) = p i b
  rw [bridgeCutTime_zero]

private theorem measurable_exteriorEndpointPair {n : ℕ} :
    Measurable (fun o : ExteriorBridgeFamily n => (exteriorLeftEndpoint o, exteriorRightEndpoint o)) := by
  apply Continuous.measurable
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      (continuous_eval_const (x := unitTimeOne)).comp (continuous_fst.comp (continuous_apply i))
  · exact continuous_pi fun i =>
      (continuous_eval_const (x := unitTimeZero)).comp (continuous_snd.comp (continuous_apply i))

/-- Once the two cut endpoints are in compact separated sets with high
probability, the whole middle path lies in a compact strictly ordered set
with high probability as well. -/
theorem interiorCut_measure_compl_le {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {a b : UnitTime} (hab : a < b)
    {K L : Set (Fin n → ℝ)} (hK : IsCompact K) (hL : IsCompact L)
    {C : Set (BridgeFamily n)} (hC : IsCompact C)
    {ε : ℝ≥0∞} (hTail : ∀ o : ExteriorBridgeFamily n,
      exteriorLeftEndpoint o ∈ K → exteriorRightEndpoint o ∈ L →
      segmentNonintersectingBridgeMeasure ((b : ℝ) - a) o Cᶜ ≤ ε) :
    let Q := nonintersectingUnitBridgeMeasure x y
    Q (bridgeFamilyInterior a b hab.le ⁻¹' Cᶜ) ≤
      Q (observeBridgeFamily a ⁻¹' Kᶜ) + Q (observeBridgeFamily b ⁻¹' Lᶜ) + ε := by
  dsimp only
  let Q := nonintersectingUnitBridgeMeasure x y
  let O := @bridgeFamilyExterior n a b
  let I := @bridgeFamilyInterior n a b hab.le
  let d := (b : ℝ) - a
  let E : Set (ExteriorBridgeFamily n) :=
    (fun o => (exteriorLeftEndpoint o, exteriorRightEndpoint o)) ⁻¹' (K ×ˢ L)
  have hO : Measurable O := (continuous_bridgeFamilyExterior a b).measurable
  have hE : MeasurableSet E := measurable_exteriorEndpointPair
    (hK.isClosed.measurableSet.prod hL.isClosed.measurableSet)
  have hP : MeasurableSet (I ⁻¹' Cᶜ) :=
    (continuous_bridgeFamilyInterior a b hab.le).measurable hC.isClosed.measurableSet.compl
  haveI : IsProbabilityMeasure Q := nonintersectingUnitBridgeMeasure_isProbabilityMeasure hx hy
  haveI : IsProbabilityMeasure (Q.map O) := Measure.isProbabilityMeasure_map hO.aemeasurable
  let G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞ :=
    (E ×ˢ Cᶜ).indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator (hE.prod hC.isClosed.measurableSet.compl)
  have hMark := nonintersectingUnitBridge_markov_cut x y hab G hG
  have hG' : (fun p => G (O p, I p)) =
      ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ).indicator (fun _ => 1) := rfl
  have hM' (o : ExteriorBridgeFamily n) :
      (∫⁻ f, G (o, f) ∂segmentNonintersectingBridgeMeasure d o) ≤ ε := by
    by_cases ho : o ∈ E
    · have he : (fun f => G (o, f)) = Cᶜ.indicator (fun _ => 1) := by
        funext f
        by_cases hf : f ∈ Cᶜ
        · exact (Set.indicator_of_mem (show (o, f) ∈ E ×ˢ Cᶜ from ⟨ho, hf⟩) _).trans
            (Set.indicator_of_mem hf (fun _ => (1 : ℝ≥0∞))).symm
        · exact (Set.indicator_of_notMem (fun h : (o, f) ∈ E ×ˢ Cᶜ => hf h.2) _).trans
            (Set.indicator_of_notMem hf (fun _ => (1 : ℝ≥0∞))).symm
      rw [he, lintegral_indicator hC.isClosed.measurableSet.compl, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
      exact hTail o ho.1 ho.2
    · have he : (fun f => G (o, f)) = fun _ => 0 := by
        funext f
        exact Set.indicator_of_notMem (fun h : (o, f) ∈ E ×ˢ Cᶜ => ho h.1) _
      rw [he, lintegral_zero]
      exact zero_le
  have hGood : Q ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ) ≤ ε := by
    rw [← Measure.restrict_apply_univ, ← one_mul (Q.restrict ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ) univ),
      ← lintegral_const, ← lintegral_indicator ((hO hE).inter hP), ← hG']
    change (∫⁻ p, G (O p, I p) ∂Q) ≤ ε
    rw [hMark]
    exact lintegral_le_const (ae_of_all _ hM')
  have hBad : (O ⁻¹' E)ᶜ = (observeBridgeFamily a ⁻¹' Kᶜ) ∪ (observeBridgeFamily b ⁻¹' Lᶜ) := by
    ext p
    change ¬ (exteriorLeftEndpoint (O p) ∈ K ∧ exteriorRightEndpoint (O p) ∈ L) ↔ _
    rw [observeExterior_left, observeExterior_right]
    simp
    tauto
  have hPSub : I ⁻¹' Cᶜ ⊆ ((O ⁻¹' E)ᶜ) ∪ ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ) := by
    intro p hp
    by_cases h : p ∈ O ⁻¹' E
    · exact Or.inr ⟨h, hp⟩
    · exact Or.inl h
  calc
    Q (I ⁻¹' Cᶜ) ≤ Q ((O ⁻¹' E)ᶜ ∪ ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ)) := measure_mono hPSub
    _ ≤ Q ((O ⁻¹' E)ᶜ) + Q ((O ⁻¹' E) ∩ I ⁻¹' Cᶜ) := measure_union_le _ _
    _ ≤ Q (observeBridgeFamily a ⁻¹' Kᶜ) + Q (observeBridgeFamily b ⁻¹' Lᶜ) + ε := by
      rw [hBad]
      exact add_le_add (measure_union_le _ _) hGood

/-- Full path control on any fixed rational interior interval, uniformly
along strictly ordered endpoint arrays converging into the closed chamber. -/
theorem exists_eventually_compact_ordered_interiorCut {n : ℕ} (a₀ a₁ b₀ b₁ : ℕ)
    (hab : rationalBridgeTime a₀ a₁ < rationalBridgeTime b₀ b₁)
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : Set (BridgeFamily n), IsCompact C ∧ C ⊆ strictlyOrderedBridges n ∧
      ∀ᶠ j in atTop, (nonintersectingUnitBridgeMeasure (xs j).val (ys j).val)
        (bridgeFamilyInterior (rationalBridgeTime a₀ a₁) (rationalBridgeTime b₀ b₁) hab.le ⁻¹' Cᶜ) ≤
          ε + ε + ε := by
  obtain ⟨K, hK, hKs, hKtail⟩ := exists_eventually_compact_rationalBridgeSnapshots a₀ a₁ hx hy hε hε₁
  obtain ⟨L, hL, hLs, hLtail⟩ := exists_eventually_compact_rationalBridgeSnapshots b₀ b₁ hx hy hε hε₁
  have hd : 0 < (rationalBridgeTime b₀ b₁ : ℝ) - (rationalBridgeTime a₀ a₁ : ℝ) :=
    sub_pos.mpr (show (rationalBridgeTime a₀ a₁ : ℝ) < (rationalBridgeTime b₀ b₁ : ℝ) from hab)
  obtain ⟨C, hC, hCs, hTail⟩ := exists_compact_segmentNonintersectingBridgeMeasure hd hK hL hKs hLs hε hε₁
  refine ⟨C, hC, hCs, ?_⟩
  filter_upwards [hKtail, hLtail] with j hj₁ hj₂
  exact (interiorCut_measure_compl_le (xs j).property (ys j).property hab hK hL hC hTail).trans
    (add_le_add_left (add_le_add hj₁ hj₂) _)

end

end SixVertexJams.Dyson
