import AggarwalHuang.FixedBridgeLowerGibbsReference
import AggarwalHuang.TopBridgeResampling
import AggarwalHuang.CouplingResamplingImprovement

/-!
# A lower reference comparison above an unresampled finite bridge curve

The selected top paths have their actual conditional bridge law above
the next path. Its invariant resampling kernel permits comparison with
a Gibbs reference on a good event for that unresampled lower path.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- A good event for a finite bridge's unresampled lower curve gives
the lower crossing bound, with its actual probability as additive error. -/
theorem topBridge_lowerCrossing_le_gibbsReference
    {m n : ℕ} (hTop : m+1 < n)
    (x y : Fin n → ℝ) (l : UnitTime → EReal) (hl : Continuous l)
    (hAccepted : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)))
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b)
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m a b] D)
    (hHalf : (1:ℝ≥0∞)/2 ≤ ν D)
    (hX : ∀ Y ∈ D,normalizedEndpoint a b 0 a m Y ≤ fun i => x (topBridgePick hTop i))
    (hY : ∀ Y ∈ D,normalizedEndpoint a b 0 b m Y ≤ fun i => y (topBridgePick hTop i))
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hWall : ∀ p ∈ G,∀ Y ∈ D,
      normalizedFloor a b 0 m Y ≤ fun t => (p (topBridgeLowerIndex hTop) t:EReal))
    (i : Fin (m+1)) (g : UnitPath) :
    let P := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent l (fun _ => ⊤))
    P {p | ∃ t : UnitTime,p (topBridgePick hTop i) t < g t} ≤ P Gᶜ+
      2*ν (extractBlock a b 0 m ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile true i g)ᶜ)) := by
  intro P
  let E := unitBridgeAvoidanceEvent (n := n) l (fun _ => ⊤)
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl continuous_const
  let F : Set (BridgeFamily n) := {p | ∃ t : UnitTime,p (topBridgePick hTop i) t < g t}
  have hF : MeasurableSet F := by
    have hEq : F=⋃ t : UnitTime,{p : BridgeFamily n | p (topBridgePick hTop i) t < g t} := by
      ext p
      simp only [F,mem_setOf_eq,mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt
      ((continuous_eval_const t).comp (continuous_apply (topBridgePick hTop i))) continuous_const).measurableSet
  let K := bridgeSubsetResamplingKernel (topBridgePick hTop)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ P=P := bridgeSubsetResamplingKernel_invariant _ _ hE
  haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAccepted
  let c := 2*ν (extractBlock a b 0 m ⁻¹'
    (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile true i g)ᶜ))
  have hAE : ∀ᵐ p ∂P,p ∈ E ∧
      (fun j => p j unitTimeZero)=x ∧ (fun j => p j unitTimeOne)=y :=
    (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hBound : ∀ᵐ p ∂P,K p F ≤ (Gᶜ).indicator (fun _ => (1:ℝ≥0∞)) p+c := by
    filter_upwards [hAE] with p hp
    by_cases hpG : p ∈ G
    · rw [indicator_of_notMem (show p ∉ Gᶜ from fun h => h hpG),zero_add]
      have hPos := topBridge_resampling_acceptance_pos hTop x y hp.1 hp.2
      have hFormula := bridgeSubsetResamplingKernel_top_formula hTop x y l hl hp.1 hPos
      have hReplace : Measurable (replaceBridgeSubset (topBridgePick hTop) p) :=
        (measurable_replaceBridgeSubset (topBridgePick hTop)).comp
          (measurable_const.prodMk measurable_id)
      have hPre : replaceBridgeSubset (topBridgePick hTop) p ⁻¹' F=(bridgeProfile true i g)ᶜ := by
        ext z
        simp only [mem_preimage,F,mem_setOf_eq,replaceBridgeSubset_at_pick,
          mem_compl_iff,bridgeProfile,if_true,not_forall,not_le]
      change bridgeSubsetResamplingKernel _ _ _ p F ≤ c
      rw [hFormula,Measure.map_apply hReplace hF,hPre]
      exact fixedBridge_lowerCrossing_le_gibbsReference hν hab m
        (fun j => x (topBridgePick hTop j)) (fun j => y (topBridgePick hTop j))
        (fun t => (p (topBridgeLowerIndex hTop) t:EReal))
        (continuous_coe_real_ereal.comp (p (topBridgeLowerIndex hTop)).continuous)
        hPos hD hHalf hX hY (fun Y hYD => hWall p hpG Y hYD) i g
    · rw [indicator_of_mem (show p ∈ Gᶜ from hpG)]
      exact (prob_le_one (μ := K p)).trans le_self_add
  rw [← invariantKernel_event_integral P K hInv hF]
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator hG.compl),
    lintegral_indicator hG.compl,lintegral_const,lintegral_const,
    Measure.restrict_apply_univ,measure_univ,mul_one,one_mul]

end
end AggarwalHuang
