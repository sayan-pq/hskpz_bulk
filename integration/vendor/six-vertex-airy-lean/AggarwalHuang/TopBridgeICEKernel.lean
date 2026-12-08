import AggarwalHuang.TopBridgeResampling
import AggarwalHuang.TallPreliminaryFloorExtension

/-!
# The completed ICE event under top-rank conditional resampling
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The initial coupling event for the top q curves of a finite block. -/
def finiteBridgeInitialCouplingEvent (k N q : ℕ) (L D B β R S c : ℝ) : Set (Block N) :=
  (fun p => liftTallBlock k N (scaleBridgeFamily c p)) ⁻¹'
    tallInitialCouplingEvent k q L D 2 B β R S

theorem measurableSet_finiteBridgeInitialCouplingEvent (k N q : ℕ) (L D B β R S c : ℝ) :
    MeasurableSet (finiteBridgeInitialCouplingEvent k N q L D B β R S c) :=
  ((measurable_liftTallBlock k N).comp (continuous_scaleBridgeFamily c).measurable)
    (isClosed_tallInitialCouplingEvent ..).measurableSet

theorem finiteBridgeInitialCouplingEvent_mono_rank {k N q q' : ℕ} {L D B β R S c : ℝ}
    (h : q ≤ q') :
    finiteBridgeInitialCouplingEvent k N q' L D B β R S c ⊆
      finiteBridgeInitialCouplingEvent k N q L D B β R S c := fun _ hp =>
  ⟨tallImprovedHolderEvent_mono_rank h hp.1,tallPathLocationEvent_mono_rank h hp.2⟩

private theorem lift_replacedTop_eq {k m N : ℕ} (h : m+1 < N+1)
    (p : Block N) (z : Block m) (c : ℝ) {i : ℕ} (hi : i < m+2) (t : ℝ) :
    liftTallBlock k N (scaleBridgeFamily c (replaceBridgeSubset (topBridgePick h) p z)) i t =
      liftTallBlock k (m+1) (scaleBridgeFamily c (appendUnitFloor (p (topBridgeLowerIndex h)) z)) i t := by
  have hiN : i < N+1 := hi.trans_le (by omega)
  simp only [liftTallBlock,dif_pos hiN,dif_pos hi,ContinuousMap.comp_apply]
  have hPath : replaceBridgeSubset (topBridgePick h) p z ⟨i,hiN⟩ =
      appendUnitFloor (p (topBridgeLowerIndex h)) z ⟨i,hi⟩ := by
    by_cases hTop : i < m+1
    · have hIndex : (⟨i,hiN⟩ : Fin (N+1))=topBridgePick h ⟨i,hTop⟩ := Fin.ext rfl
      have hIndex' : (⟨i,hi⟩ : Fin (m+2))=(⟨i,hTop⟩ : Fin (m+1)).castSucc := Fin.ext rfl
      rw [hIndex,replaceBridgeSubset_at_pick,hIndex',appendUnitFloor_castSucc]
    · have hI : i=m+1 := by omega
      subst i
      have hIndex : (⟨m+1,hiN⟩ : Fin (N+1))=topBridgeLowerIndex h := Fin.ext rfl
      have hIndex' : (⟨m+1,hi⟩ : Fin (m+2))=Fin.last (m+1) := Fin.ext rfl
      rw [hIndex,hIndex',appendUnitFloor_last]
      apply replaceBridgeSubset_off_pick
      rintro ⟨j,hj⟩
      have hVal := congrArg Fin.val hj
      exact (Nat.ne_of_lt j.isLt) hVal
  exact congrArg (fun f : UnitPath => (c • f) _) hPath

/-- Resampling the top ranks turns ICE on those ranks and their lower
boundary into exactly the completed ICE event for the selected block. -/
theorem replaceTopBridge_ICE_preimage {k m N : ℕ} (h : m+1 < N+1)
    (p : Block N) (L D B β R S c : ℝ) :
    replaceBridgeSubset (topBridgePick h) p ⁻¹' finiteBridgeInitialCouplingEvent k N (m+2) L D B β R S c =
      tallUnitCompletedInitialCouplingEvent k m L D B β R S c (p (topBridgeLowerIndex h)) := by
  ext z
  change _ ∈ tallInitialCouplingEvent k (m+2) L D 2 B β R S ↔
    _ ∈ tallInitialCouplingEvent k (m+2) L D 2 B β R S
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    apply forall_congr'
    intro s
    apply forall_congr'
    intro hs
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [lift_replacedTop_eq h p z c hi,lift_replacedTop_eq h p z c hi]
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [lift_replacedTop_eq h p z c hi]

/-- The actual resampling kernel's ICE failure probability is exactly
the completed ICE failure probability in the smaller conditional law. -/
theorem topBridgeResampling_ICE_failure {k m N : ℕ} (h : m+1 < N+1)
    (x y : Fin (N+1) → ℝ) (l : UnitTime → EReal) (hl : Continuous l)
    {p : Block N} (hp : p ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤))
    (hEnds : (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y)
    (L D B β R S c : ℝ) :
    bridgeSubsetResamplingKernel (topBridgePick h) (fun i => brownianUnitBridgeFromTo (x i) (y i))
      (measurableSet_unitBridgeAvoidanceEvent hl (continuous_const (y := (⊤ : EReal)))) p
      (finiteBridgeInitialCouplingEvent k N (m+2) L D B β R S c)ᶜ =
      normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick h i)) (fun i => y (topBridgePick h i)))
        (unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤))
        (tallUnitCompletedInitialCouplingEvent k m L D B β R S c (p (topBridgeLowerIndex h)))ᶜ := by
  have hRep : Measurable (replaceBridgeSubset (topBridgePick h) p) :=
    (measurable_replaceBridgeSubset _).comp (measurable_const.prodMk measurable_id)
  rw [bridgeSubsetResamplingKernel_top_formula h x y l hl hp
    (topBridge_resampling_acceptance_pos h x y hp hEnds),
    Measure.map_apply hRep (measurableSet_finiteBridgeInitialCouplingEvent ..).compl,
    preimage_compl,replaceTopBridge_ICE_preimage]

end
end AggarwalHuang
