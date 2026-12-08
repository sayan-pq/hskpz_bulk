import AggarwalHuang.UnitBridgeGapComparison
import AggarwalHuang.GaussianMeshHeightCoupling

/-!
# Pathwise height monotonicity for ordered bridges above continuous lower walls
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

/-- A monotone path coupling of the normalized unit bridge laws above two ordered lower walls. -/
theorem exists_unitBridgeHeightCoupling {n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : x ≤ x') (hY : y ≤ y') (f g : UnitPath) (hW : ∀ t, f t ≤ g t)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x' y'
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      π.toMeasure.snd = normalizedRestriction (independentUnitBridges x' y')
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) ∧
      ∀ᵐ p ∂π.toMeasure, ∀ (i : Fin (n+1)) (t : UnitTime), p.1 i t ≤ p.2 i t := by
  let μ := independentUnitBridges x y
  let ν := independentUnitBridges x' y'
  have hEnds := unitBridgeAvoidance_endpoints_of_pos (f := some f) hP
  have hEnds' := unitBridgeAvoidance_endpoints_of_pos (f := some g) hQ
  obtain ⟨hAP,hAt⟩ := bridgeUniformCond_tendsto hx hy (some f)
    (fun a ha => (hEnds a ha).1) (fun a ha => (hEnds a ha).2) hP
  obtain ⟨hBP,hBt⟩ := bridgeUniformCond_tendsto hx' hy' (some g)
    (fun b hb => (hEnds' b hb).1) (fun b hb => (hEnds' b hb).2) hQ
  let size (j : ℕ) := (2:ℕ)^(j+1)
  have hSizes : Tendsto size atTop atTop := tendsto_nat_two_pow.comp (tendsto_add_atTop_nat 1)
  have hMesh (j : ℕ) :
      ∃ γ : ProbabilityMeasure (Block n × Block n),
        γ.toMeasure.fst = μ[|uniformBlockAllowed (size j) (some f)] ∧
        γ.toMeasure.snd = ν[|uniformBlockAllowed (size j) (some g)] ∧
        ∀ᵐ p ∂γ.toMeasure, uniformBlockObservation (size j) p.1 ≤ uniformBlockObservation (size j) p.2 := by
    let k := size j - 1
    have hPos : 1 < size j := by
      dsimp only [size]
      rw [pow_succ]
      have h : 0 < (2:ℕ)^j := by positivity
      omega
    have hk : 0 < k := by dsimp only [k]; omega
    have hSize : size j = k+1 := by dsimp only [k]; omega
    let a (r : Fin k) := f (heatMeshTime (k+1) r.succ.castSucc)
    let b (r : Fin k) := g (heatMeshTime (k+1) r.succ.castSucc)
    obtain ⟨ξ,hξL,hξR,hξ⟩ := exists_gaussianMeshHeightCoupling hk hX hY a b (fun r => hW _)
    let F := meshWithEndpoints (m := k) x y
    let G := meshWithEndpoints (m := k) x' y'
    let H := Prod.map F G
    have hF : Measurable F := measurable_meshWithEndpoints _ _
    have hG : Measurable G := measurable_meshWithEndpoints _ _
    have hH : Measurable H := hF.prodMap hG
    let ξ' := ξ.map H
    have hA₀ := uniformBlockAllowed_law_unit hk hx hy (some f)
      (fun a ha => ⟨(hEnds a ha).1.le,(hEnds a ha).2.le⟩)
    have hB₀ := uniformBlockAllowed_law_unit hk hx' hy' (some g)
      (fun b hb => ⟨(hEnds' b hb).1.le,(hEnds' b hb).2.le⟩)
    let obs := uniformBlockObservation (m := n) (k+1)
    have hObs : Measurable obs := uniformBlockObservation_measurable _
    rw [hSize]
    have hA' : ξ'.toMeasure.fst = (μ[|uniformBlockAllowed (k+1) (some f)]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.fst,Measure.map_map measurable_fst hH]
      change ξ.toMeasure.map (F ∘ Prod.fst) = _
      rw [← Measure.map_map hF measurable_fst,← Measure.fst,hξL]
      exact hA₀.symm
    have hB' : ξ'.toMeasure.snd = (ν[|uniformBlockAllowed (k+1) (some g)]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd hH]
      change ξ.toMeasure.map (G ∘ Prod.snd) = _
      rw [← Measure.map_map hG measurable_snd,← Measure.snd,hξR]
      exact hB₀.symm
    have hClosed := (isClosed_gaussianMeshHeightOrder (k := k+2) (n := n)).measurableSet
    have hξ' : ∀ᵐ p ∂ξ'.toMeasure, p.1 ≤ p.2 := by
      change ∀ᵐ p ∂ξ.toMeasure.map H, p.1 ≤ p.2
      apply (ae_map_iff hH.aemeasurable hClosed).mpr
      filter_upwards [hξ] with p hp r
      change F p.1 r ≤ G p.2 r
      cases r using Fin.lastCases with
      | last => simpa only [F,G,meshWithEndpoints_last] using hY
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          simpa only [F,G,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero]
            using hX
        | succ r => simpa only [F,G,meshWithEndpoints_interior] using hp r
    have hPosA : 0 < μ (uniformBlockAllowed (k+1) (some f)) := hSize ▸ hAP j
    have hPosB : 0 < ν (uniformBlockAllowed (k+1) (some g)) := hSize ▸ hBP j
    letI : IsProbabilityMeasure (μ[|uniformBlockAllowed (k+1) (some f)]) := cond_isProbabilityMeasure hPosA.ne'
    letI : IsProbabilityMeasure (ν[|uniformBlockAllowed (k+1) (some g)]) := cond_isProbabilityMeasure hPosB.ne'
    obtain ⟨γ,hγ₁,hγ₂,hγ⟩ := exists_lifted_observation_coupling hObs hObs hA' hB'
      (R := (· ≤ ·)) hClosed hξ'
    have hγprob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ,hγ₁,measure_univ]⟩
    exact ⟨⟨γ,hγprob⟩,hγ₁,hγ₂,hγ⟩
  choose γ hγ₁ hγ₂ hγ using hMesh
  let C (r : ℕ) : Set (Block n × Block n) :=
    {p | ∀ i : Fin (n+1), p.1 i (dyadicEnumeratedTime r) ≤ p.2 i (dyadicEnumeratedTime r)}
  have hC (r : ℕ) : IsClosed (C r) := by
    dsimp only [C]
    simp only [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have hLeft : Tendsto (fun j => (γ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨μ[|unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)],cond_isProbabilityMeasure hP.ne'⟩) := by
    apply hAt.congr
    intro j
    exact Subtype.ext (hγ₁ j).symm
  have hRight : Tendsto (fun j => (γ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨ν[|unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)],cond_isProbabilityMeasure hQ.ne'⟩) := by
    apply hBt.congr
    intro j
    exact Subtype.ext (hγ₂ j).symm
  have hEv (r : ℕ) : ∀ᶠ j in atTop, ∀ᵐ p ∂(γ j).toMeasure, p ∈ C r := by
    filter_upwards [hSizes.eventually_ge_atTop r] with j hj
    obtain ⟨F,_,hF⟩ := exists_uniformMeshTime_reindex (j+1)
    filter_upwards [hγ j] with p hp
    let i : Fin (size j+1) := ⟨r,Nat.lt_succ_of_le hj⟩
    have he : dyadicEnumeratedTime r = heatMeshTime (size j) (F i) := hF i
    intro l
    rw [he]
    exact hp (F i) l
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_coupling_of_weak_marginals γ hLeft hRight C hC hEv
  refine ⟨π,congrArg Subtype.val hπ₁,congrArg Subtype.val hπ₂,?_⟩
  filter_upwards [ae_all_iff.mpr hπ] with p hp i t
  exact denseRange_dyadicEnumeratedTime.induction_on t
    (isClosed_le (p.1 i).continuous (p.2 i).continuous) (fun r => hp r i)

end
end AggarwalHuang
