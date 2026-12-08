import AggarwalHuang.BridgeCutConditional
import AggarwalHuang.ConditionalRelationCoupling
import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.BridgeSectionBottomTail

/-!
# Coupling a cut of an avoiding bridge to an ordered bridge
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Coordinatewise ordering at all unit times is closed under uniform limits. -/
def bridgeHeightOrder (n : ℕ) : Set (BridgeFamily n × BridgeFamily n) :=
  {p | ∀ (i : Fin n) (t : UnitTime), p.1 i t ≤ p.2 i t}

theorem isClosed_bridgeHeightOrder (n : ℕ) : IsClosed (bridgeHeightOrder n) := by
  simp only [bridgeHeightOrder,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- The normalized interior after cutting the original unit bridge. -/
def normalizedBridgeInterior {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    (p : BridgeFamily n) : BridgeFamily n :=
  scaleBridgeFamily (Real.sqrt ((b:ℝ)-a))⁻¹ (bridgeFamilyInterior a b hab p)

theorem continuous_normalizedBridgeInterior {n : ℕ} {a b : UnitTime} (hab : a ≤ b) :
    Continuous (normalizedBridgeInterior (n := n) hab) :=
  (continuous_scaleBridgeFamily _).comp (continuous_bridgeFamilyInterior _ _ _)

private theorem scaleBridgeFamily_inv_comp {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    scaleBridgeFamily (n := n) c⁻¹ ∘ scaleBridgeFamily c = id := by
  funext p
  ext i t
  simp [scaleBridgeFamily,hc]

open scoped ProbabilityTheory

/-- The ordered coupling can be produced whenever the exterior-cut
endpoints and walls satisfy the pointwise monotonicity hypotheses.
Its probability of failure is bounded by the bad exterior mass. -/
theorem exists_avoidingBridge_cut_height_coupling
    {n : ℕ} {x y x' y' : Fin (n+1) → ℝ} {a b : UnitTime} (hab : a < b)
    (f g : UnitPath) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x' y'
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hWall : ∀ t : UnitTime,
      f (bridgeCutTime a b hab.le t) / Real.sqrt ((b:ℝ)-a) ≤ g t)
    {A : Set (ExteriorBridgeFamily (n+1))} (hA : MeasurableSet A)
    (hBounds : ∀ o ∈ A,
      let c := Real.sqrt ((b:ℝ)-a)
      StrictAnti (segmentEndpointNormalizer c o) ∧ StrictAnti (segmentRightEndpointNormalizer c o) ∧
        segmentEndpointNormalizer c o ≤ x' ∧ segmentRightEndpointNormalizer c o ≤ y') :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x' y')
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
      π.toMeasure {p | ¬(normalizedBridgeInterior hab.le p.1,p.2) ∈ bridgeHeightOrder (n+1)} ≤
        (μ.map (bridgeFamilyExterior a b)) Aᶜ := by
  intro μ ν
  let l (t : UnitTime) : EReal := f t
  have hL : Continuous l := continuous_coe_real_ereal.comp f.continuous
  let fCut := f.comp (bridgeCutTime a b hab.le)
  let d := (b:ℝ)-a
  have hd : 0 < d := sub_pos.mpr hab
  let c := Real.sqrt d
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  let S := scaleBridgeFamily (n := n+1) c⁻¹
  have hS : Measurable S := (continuous_scaleBridgeFamily _).measurable
  let K := bridgeCutInteriorKernel (n := n+1) hab.le hL
  let K' := K.map S
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map K hS
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hQ
  let O := bridgeFamilyExterior (n := n+1) a b
  let ρ : ProbabilityMeasure (ExteriorBridgeFamily (n+1)) :=
    ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure (Block n))
      O
  let J := Kernel.const (ExteriorBridgeFamily (n+1)) ν
  let C := bridgeHeightOrder (n+1)
  have hρ : ρ.toMeasure = μ.map O := rfl
  have hEq := bridgeCutInteriorKernel_ae_eq_avoidance x y hab hL
  change ∀ᵐ o ∂ρ.toMeasure, K o = normalizedRestriction (segmentIndependentBridgeMeasure d o)
    (unitBridgeAvoidanceEvent (fun t => (fCut t : EReal)) (fun _ => ⊤)) at hEq
  have hCpl : ∀ᵐ o ∂ρ.toMeasure, o ∈ A → ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst=K' o ∧ π.toMeasure.snd=J o ∧ ∀ᵐ z ∂π.toMeasure, z ∈ C := by
    filter_upwards [hEq] with o ho hOA
    let X := segmentEndpointNormalizer c o
    let Y := segmentRightEndpointNormalizer c o
    let F := c⁻¹ • fCut
    let E := unitBridgeAvoidanceEvent (n := n+1) (fun t => (F t : EReal)) (fun _ => ⊤)
    have hKo : K' o = normalizedRestriction (independentUnitBridges X Y) E := by
      rw [show K' o = (K o).map S from Kernel.map_apply _ hS _,ho]
      have hMap := avoidingSegmentBridge_map_scale hd o fCut
      dsimp only at hMap
      rw [hMap,Measure.map_map hS (continuous_scaleBridgeFamily _).measurable]
      rw [scaleBridgeFamily_inv_comp hc.ne',Measure.map_id]
    have hPos : 0 < independentUnitBridges X Y E := by
      by_contra! h
      have h0 := nonpos_iff_eq_zero.mp h
      have hOne : K' o univ=1 := measure_univ
      simp only [hKo,normalizedRestriction,Measure.restrict_eq_zero.mpr h0,smul_zero,Measure.coe_zero,Pi.zero_apply]
        at hOne
      exact zero_ne_one hOne
    have hFloor (t : UnitTime) : F t ≤ g t := by
      simpa only [F,ContinuousMap.smul_apply,smul_eq_mul,inv_mul_eq_div,fCut,
        ContinuousMap.comp_apply] using hWall t
    obtain ⟨hX,hY,hL₀,hR₀⟩ := hBounds o hOA
    obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_unitBridgeHeightCoupling hX hY hx' hy' hL₀ hR₀
      F g hFloor hPos hQ
    exact ⟨π,hLπ.trans hKo.symm,hRπ,hπ⟩
  obtain ⟨ξ,hξL,hξR,hξ⟩ := exists_mixture_coupling_of_good_set ρ K' J
    (isClosed_bridgeHeightOrder _) hA hCpl
  have hE : K' ∘ₘ ρ.toMeasure = μ.map (normalizedBridgeInterior hab.le) := by
    rw [hρ,← Measure.map_comp _ _ hS,← avoidingUnitBridge_interior_eq_mixture x y hab hL,
      Measure.map_map hS (continuous_bridgeFamilyInterior _ _ _).measurable]
    rfl
  have hJ : J ∘ₘ ρ.toMeasure = ν := by
    change Kernel.const _ ν ∘ₘ ρ.toMeasure = ν
    rw [Measure.const_comp,measure_univ,one_smul]
  let T := normalizedBridgeInterior (n := n+1) hab.le
  have hT := (continuous_normalizedBridgeInterior (n := n+1) hab.le).measurable
  obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_coupling_map_standardBorel_observations hT
    (measurable_id (α := Block n)) (hξL.trans hE) (hξR.trans (hJ.trans Measure.map_id.symm))
  have hπprob : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,hLπ,measure_univ]⟩
  refine ⟨⟨π,hπprob⟩,hLπ,hRπ,?_⟩
  rw [← hπ,Measure.map_apply (hT.prodMap measurable_id) (isClosed_bridgeHeightOrder _).measurableSet.compl,
    hρ] at hξ
  exact hξ

end
end AggarwalHuang
