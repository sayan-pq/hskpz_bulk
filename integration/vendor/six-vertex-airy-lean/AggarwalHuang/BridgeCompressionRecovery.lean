import AggarwalHuang.BridgeCompressedComparison
import AggarwalHuang.TallPreliminaryHeightGeometry

/-!
# Quantitative recovery of the uncompressed bridge
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Recovering the uncompressed bridge loses only the time-shift modulus,
the bridge translation, and the lower location bound. -/
theorem exists_avoidingBridge_near_coupling
    {n r : ℕ} {x y : Fin (n+1) → ℝ} {a b : UnitTime} (hab : a < b)
    (f g : UnitPath) (hx : StrictAnti x) (hy : StrictAnti y) {H M V : ℝ}
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hScale : 1/2 ≤ Real.sqrt ((b:ℝ)-a))
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hWall : ∀ t : UnitTime,
      f (bridgeCutTime a b hab.le t) ≤ Real.sqrt ((b:ℝ)-a)*g t+H)
    {G : Set (Block n)} (hG : MeasurableSet G)
    (hGood : ∀ p ∈ G,
      StrictAnti (fun i => p i a) ∧ StrictAnti (fun i => p i b) ∧
      (∀ i, p i a ≤ Real.sqrt ((b:ℝ)-a)*x i+H) ∧
      (∀ i, p i b ≤ Real.sqrt ((b:ℝ)-a)*y i+H) ∧
      (∀ (i : Fin (n+1)), i.val < r → ∀ t : UnitTime,
        |p i (bridgeCutTime a b hab.le t)-p i t| ≤ M ∧ -V ≤ p i t)) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
      π.toMeasure {p | ¬∀ (i : Fin (n+1)), i.val < r → ∀ t : UnitTime,
        p.1 i t-(2*(M+H)+2*(1-Real.sqrt ((b:ℝ)-a))*V) ≤ p.2 i t} ≤
        2*μ Gᶜ := by
  intro μ ν
  let c := Real.sqrt ((b:ℝ)-a)
  have hc : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hc₁ : c ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith only [a.property.1,b.property.2]
  let A : Set (ExteriorBridgeFamily (n+1)) :=
    {o | StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o) ∧
      (∀ i, exteriorLeftEndpoint o i ≤ c*x i+H) ∧
      (∀ i, exteriorRightEndpoint o i ≤ c*y i+H)}
  have hLE : Continuous (exteriorLeftEndpoint (n := n+1)) := by
    apply continuous_pi
    intro i
    exact (continuous_eval_const (x := unitTimeOne)).comp (continuous_fst.comp (continuous_apply i))
  have hRE : Continuous (exteriorRightEndpoint (n := n+1)) := by
    apply continuous_pi
    intro i
    exact (continuous_eval_const (x := unitTimeZero)).comp (continuous_snd.comp (continuous_apply i))
  have hSA : IsOpen {v : Fin (n+1) → ℝ | StrictAnti v} := by
    have hE : {v : Fin (n+1) → ℝ | StrictAnti v} =
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {v | v j < v i} := by ext v; simp [StrictAnti]
    rw [hE]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun (_ : i < j) => isOpen_lt (continuous_apply j) (continuous_apply i)
  have hA : MeasurableSet A := by
    change MeasurableSet ((exteriorLeftEndpoint ⁻¹' {v | StrictAnti v}) ∩
      ((exteriorRightEndpoint ⁻¹' {v | StrictAnti v}) ∩
        ({o | ∀ i, exteriorLeftEndpoint o i ≤ c*x i+H} ∩
          {o | ∀ i, exteriorRightEndpoint o i ≤ c*y i+H})))
    apply ((hLE.isOpen_preimage _ hSA).measurableSet).inter
    apply ((hRE.isOpen_preimage _ hSA).measurableSet).inter
    have hLeft : MeasurableSet {o : ExteriorBridgeFamily (n+1) |
        ∀ i, exteriorLeftEndpoint o i ≤ c*x i+H} := by
      simpa only [setOf_forall,Function.comp_def] using MeasurableSet.iInter (fun i : Fin (n+1) =>
        measurableSet_le ((continuous_apply i).comp hLE).measurable
          (measurable_const (a := c*x i+H)))
    have hRight : MeasurableSet {o : ExteriorBridgeFamily (n+1) |
        ∀ i, exteriorRightEndpoint o i ≤ c*y i+H} := by
      simpa only [setOf_forall,Function.comp_def] using MeasurableSet.iInter (fun i : Fin (n+1) =>
        measurableSet_le ((continuous_apply i).comp hRE).measurable
          (measurable_const (a := c*y i+H)))
    exact hLeft.inter hRight
  have hABounds (o : ExteriorBridgeFamily (n+1)) (ho : o ∈ A) :
      StrictAnti (segmentEndpointNormalizer c o) ∧ StrictAnti (segmentRightEndpointNormalizer c o) ∧
      (∀ i, exteriorLeftEndpoint o i ≤ c*x i+H) ∧ (∀ i, exteriorRightEndpoint o i ≤ c*y i+H) :=
    ⟨fun _ _ hij => div_lt_div_of_pos_right (ho.1 hij) hc,
      fun _ _ hij => div_lt_div_of_pos_right (ho.2.1 hij) hc,ho.2.2⟩
  have hPreGood (p : Block n) (hp : p ∈ G) : bridgeFamilyExterior a b p ∈ A := by
    have hEndpoints : exteriorLeftEndpoint (bridgeFamilyExterior a b p)=(fun i => p i a) ∧
        exteriorRightEndpoint (bridgeFamilyExterior a b p)=(fun i => p i b) := by
      constructor
      · funext i
        exact congrArg (fun q : UnitTime => p i q) (bridgeCutTime_one unitTimeZero a _)
      · funext i
        exact congrArg (fun q : UnitTime => p i q) (bridgeCutTime_zero b unitTimeOne _)
    rw [show (bridgeFamilyExterior a b p ∈ A) =
      (StrictAnti (exteriorLeftEndpoint (bridgeFamilyExterior a b p)) ∧
        StrictAnti (exteriorRightEndpoint (bridgeFamilyExterior a b p)) ∧
        (∀ i, exteriorLeftEndpoint (bridgeFamilyExterior a b p) i ≤ c*x i+H) ∧
        (∀ i, exteriorRightEndpoint (bridgeFamilyExterior a b p) i ≤ c*y i+H)) from rfl,
      hEndpoints.1,hEndpoints.2]
    have h := hGood p hp
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨π,hL,hR,hCut⟩ := exists_compressedBridge_comparison hab f g hx hy H hP hQ hWall hA hABounds
  have hBad : (μ.map (bridgeFamilyExterior a b)) Aᶜ ≤ μ Gᶜ := by
    rw [Measure.map_apply (continuous_bridgeFamilyExterior a b).measurable hA.compl]
    exact measure_mono (fun p hp hPG => hp (hPreGood p hPG))
  let E : Set (Block n × Block n) :=
    {p | ¬∀ (i : Fin (n+1)) (t : UnitTime),
      p.1 i (bridgeCutTime a b hab.le t) ≤ c*p.2 i t+H}
  let B : Set (Block n × Block n) :=
    {p | ¬∀ (i : Fin (n+1)), i.val < r → ∀ t : UnitTime,
      p.1 i t-(2*(M+H)+2*(1-c)*V) ≤ p.2 i t}
  have hSub : B ⊆ E ∪ (Prod.fst ⁻¹' Gᶜ) := by
    intro p hp
    by_cases hPG : p.1 ∈ G
    · apply Or.inl
      intro hE
      apply hp
      intro i hi t
      obtain ⟨hMove,hLoc⟩ := (hGood p.1 hPG).2.2.2.2 i hi t
      have hXY := hE i t
      have hComp : p.1 i t-(M+H) ≤ (1-(1-c))*p.2 i t := by
        have hMove' := (abs_le.mp hMove).1
        linarith only [hXY,hMove']
      exact tallPreliminary_recover_height_of_compression
        (sub_nonneg.mpr hc₁) (by linarith only [hScale])
        (add_nonneg hM hH) hV hLoc hComp
    · exact Or.inr hPG
  refine ⟨π,hL,hR,?_⟩
  change π.toMeasure B ≤ 2*μ Gᶜ
  calc
    _ ≤ π.toMeasure (E ∪ (Prod.fst ⁻¹' Gᶜ)) := measure_mono hSub
    _ ≤ π.toMeasure E + π.toMeasure (Prod.fst ⁻¹' Gᶜ) := measure_union_le _ _
    _ ≤ μ Gᶜ+μ Gᶜ := by
      rw [← Measure.fst_apply hG.compl,hL]
      exact add_le_add_left (hCut.trans hBad) _
    _ = _ := (two_mul _).symm

end
end AggarwalHuang
