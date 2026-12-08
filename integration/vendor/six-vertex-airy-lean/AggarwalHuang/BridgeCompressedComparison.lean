import AHPortCompat
import AggarwalHuang.BridgeCutHeightCoupling

/-!
# Undoing the height compression in an actual bridge coupling
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Adding a constant preserves strict endpoint ordering. -/
private theorem strictAnti_add_const {n : ℕ} {x : Fin n → ℝ} (hx : StrictAnti x) (h : ℝ) :
    StrictAnti (fun i => x i+h) := fun _ _ hij => add_lt_add_left (hx hij) h

/-- A cut comparison with the translated bridge is a comparison with
the original bridge after restoring the constant translation. -/
theorem exists_compressedBridge_comparison
    {n : ℕ} {x y : Fin (n+1) → ℝ} {a b : UnitTime} (hab : a < b)
    (f g : UnitPath) (hx : StrictAnti x) (hy : StrictAnti y) (H : ℝ)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hWall : ∀ t : UnitTime,
      f (bridgeCutTime a b hab.le t) ≤ Real.sqrt ((b:ℝ)-a)*g t+H)
    {A : Set (ExteriorBridgeFamily (n+1))} (hA : MeasurableSet A)
    (hBounds : ∀ o ∈ A,
      let c := Real.sqrt ((b:ℝ)-a)
      StrictAnti (segmentEndpointNormalizer c o) ∧ StrictAnti (segmentRightEndpointNormalizer c o) ∧
        (∀ i, exteriorLeftEndpoint o i ≤ c*x i+H) ∧
          (∀ i, exteriorRightEndpoint o i ≤ c*y i+H)) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
      π.toMeasure {p | ¬∀ (i : Fin (n+1)) (t : UnitTime),
        p.1 i (bridgeCutTime a b hab.le t) ≤ Real.sqrt ((b:ℝ)-a)*p.2 i t+H} ≤
        (μ.map (bridgeFamilyExterior a b)) Aᶜ := by
  intro μ ν
  let c := Real.sqrt ((b:ℝ)-a)
  have hc : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let h := H/c
  let g' := g+unitChord h h
  let T := unitBlockChordShift (n := n+1) (unitChord h h)
  have hT := (continuous_unitBlockChordShift (n := n+1) (unitChord h h)).measurable
  let x' (i : Fin (n+1)) := x i+h
  let y' (i : Fin (n+1)) := y i+h
  let ν' := normalizedRestriction (independentUnitBridges x' y')
    (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤))
  have hMap : ν.map T=ν' := avoidingUnitBridge_map_chordShift x y g h h
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hQ
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  haveI : IsProbabilityMeasure ν' := by
    rw [← hMap]
    exact Measure.isProbabilityMeasure_map hT.aemeasurable
  have hQ' : 0 < independentUnitBridges x' y'
      (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤)) := by
    exact normalizedRestriction_acceptance_pos_of_map hT hMap hQ
  have hW (t : UnitTime) : f (bridgeCutTime a b hab.le t)/c ≤ g' t := by
    change _ ≤ g t+(h+(h-h)*(t:ℝ))
    simp only [sub_self,zero_mul,add_zero]
    apply (div_le_iff₀ hc).mpr
    nlinarith only [hWall t,div_mul_cancel₀ H hc.ne']
  have hB (o : ExteriorBridgeFamily (n+1)) (ho : o ∈ A) :
      StrictAnti (segmentEndpointNormalizer c o) ∧ StrictAnti (segmentRightEndpointNormalizer c o) ∧
        segmentEndpointNormalizer c o ≤ x' ∧ segmentRightEndpointNormalizer c o ≤ y' := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hBounds o ho
    refine ⟨h₁,h₂,fun i => ?_,fun i => ?_⟩
    · change exteriorLeftEndpoint o i/c ≤ x i+H/c
      apply (div_le_iff₀ hc).mpr
      nlinarith only [h₃ i,div_mul_cancel₀ H hc.ne']
    · change exteriorRightEndpoint o i/c ≤ y i+H/c
      apply (div_le_iff₀ hc).mpr
      nlinarith only [h₄ i,div_mul_cancel₀ H hc.ne']
  obtain ⟨ξ,hL,hR,hRel⟩ := exists_avoidingBridge_cut_height_coupling hab f g'
    (strictAnti_add_const hx h) (strictAnti_add_const hy h) hP hQ' hW hA hB
  obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_coupling_map_standardBorel_observations
    (measurable_id (α := Block n)) hT (hL.trans Measure.map_id.symm) (hR.trans hMap.symm)
  have hπprob : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,hLπ,measure_univ]⟩
  refine ⟨⟨π,hπprob⟩,hLπ,hRπ,?_⟩
  have hBad : MeasurableSet {p : Block n × Block n |
      ¬(normalizedBridgeInterior hab.le p.1,p.2) ∈ bridgeHeightOrder (n+1)} :=
    ((continuous_normalizedBridgeInterior (n := n+1) hab.le).prodMap continuous_id).measurable
      (isClosed_bridgeHeightOrder _).measurableSet.compl
  rw [← hπ,Measure.map_apply (measurable_id.prodMap hT) hBad] at hRel
  have hEq : (Prod.map id T) ⁻¹' {p : Block n × Block n |
      ¬(normalizedBridgeInterior hab.le p.1,p.2) ∈ bridgeHeightOrder (n+1)} =
      {p | ¬∀ (i : Fin (n+1)) (t : UnitTime),
        p.1 i (bridgeCutTime a b hab.le t) ≤ c*p.2 i t+H} := by
    ext p
    change (¬∀ i t, c⁻¹*p.1 i (bridgeCutTime a b hab.le t) ≤ p.2 i t+(h+(h-h)*(t:ℝ))) ↔ _
    simp only [sub_self,zero_mul,add_zero]
    apply not_congr
    apply forall_congr'
    intro i
    apply forall_congr'
    intro t
    rw [inv_mul_eq_div,div_le_iff₀ hc]
    dsimp only [h]
    rw [add_mul,div_mul_cancel₀ _ hc.ne',mul_comm (p.2 i t)]
  exact hEq ▸ hRel

end
end AggarwalHuang
