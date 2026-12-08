import AggarwalHuang.TopBridgeCouplingLift
import AggarwalHuang.BridgeUnitTransforms

/-!
# The initial coupling from a uniform lower-floor discrepancy
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The base of the Section 13 induction is a monotone coupling after
translating the comparison law by the lower-floor discrepancy. -/
theorem exists_avoidingBridge_floorGap_coupling
    {n : ℕ} {x y : Fin (n+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (f g : UnitPath) {e : ℝ} (he : 0 ≤ e)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hGap : ∀ t, f t-e ≤ g t) :
    ∃ γ : ProbabilityMeasure (Block n × Block n),
      γ.toMeasure.fst=normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      γ.toMeasure.snd=normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) ∧
      γ.toMeasure (finiteBridgeNearOrder (n+1) (n+1) e)ᶜ=0 := by
  let μ := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
  let ν := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hQ
  let g' := g+unitChord e e
  let T := unitBlockChordShift (n := n+1) (unitChord e e)
  let ν' := normalizedRestriction (independentUnitBridges (fun i => x i+e) (fun i => y i+e))
    (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤))
  have hT : Measurable T := (continuous_unitBlockChordShift _).measurable
  have hMap : ν.map T=ν' := avoidingUnitBridge_map_chordShift x y g e e
  have hPos : 0 < independentUnitBridges (fun i => x i+e) (fun i => y i+e)
      (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤)) :=
    normalizedRestriction_acceptance_pos_of_map hT hMap hQ
  have hWall (t : UnitTime) : f t ≤ g' t := by
    change f t ≤ g t+(e+(e-e)*(t:ℝ))
    have h := hGap t
    linarith only [h]
  obtain ⟨ξ,hξL,hξR,hξ⟩ := exists_unitBridgeHeightCoupling hx hy
    (fun _ _ h => add_lt_add_left (hx h) e) (fun _ _ h => add_lt_add_left (hy h) e)
    (fun _ => le_add_of_nonneg_right he) (fun _ => le_add_of_nonneg_right he)
    f g' hWall hP hPos
  obtain ⟨γ,hγL,hγR,hγ⟩ := exists_coupling_map_standardBorel_observations (μ := μ) (ν := ν)
    (measurable_id (α := Block n)) hT (hξL.trans Measure.map_id.symm) (hξR.trans hMap.symm)
  have hγprob : IsProbabilityMeasure γ := ⟨by
    rw [← Measure.fst_univ,hγL]
    exact (normalizedRestriction_isProbability _ hP).measure_univ⟩
  refine ⟨⟨γ,hγprob⟩,hγL,hγR,?_⟩
  have hRel : ∀ᵐ z ∂γ, z ∈ finiteBridgeNearOrder (n+1) (n+1) e := by
    have hObs : ∀ᵐ z ∂γ, ∀ (i : Fin (n+1)) (t : UnitTime), z.1 i t ≤ T z.2 i t := by
      refine ae_of_ae_map (f := Prod.map id T)
        (p := fun z : Block n × Block n => ∀ i t, z.1 i t ≤ z.2 i t)
        (measurable_id.prodMap hT).aemeasurable ?_
      rw [hγ]
      exact hξ
    filter_upwards [hObs] with z hz i hi t
    have h := hz i t
    change z.1 i t ≤ z.2 i t+(e+(e-e)*(t:ℝ)) at h
    linarith only [h]
  exact ae_iff.mp hRel

end
end AggarwalHuang
