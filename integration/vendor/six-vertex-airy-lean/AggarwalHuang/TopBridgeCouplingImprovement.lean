import AggarwalHuang.TopBridgeCouplingLift

/-!
# Improving full bridge couplings by a proved local top-rank coupling
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The conditional top-rank estimate extends to an improvement of any
coupling of the full bridge laws, with an additive ICE failure budget. -/
theorem exists_topBridge_resampling_improvement_extendedWalls
    {k m N r : ℕ} (hTop : m+1 < N+1) (hr : r ≤ m+1)
    (L D B β R S c eOld eNew : ℝ) (F : ℝ≥0∞) (hF : F ≠ ∞)
    {x y : Fin (N+1) → ℝ}
    (l u : UnitTime → EReal) (hl : Continuous l) (hu : Continuous u)
    (Cold : Set (Block N × Block N)) (hCold : MeasurableSet Cold)
    (hLowerGap : ∀ z ∈ Cold, ∀ t : UnitTime,
      z.1 (topBridgeLowerIndex hTop) t-eOld ≤ z.2 (topBridgeLowerIndex hTop) t)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent l (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent u (fun _ => ⊤)))
    (hLocal : ∀ f' g' : UnitPath,
      0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (f' t : EReal)) (fun _ => ⊤)) →
      0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤)) →
      (∀ t : UnitTime, f' t-eOld ≤ g' t) →
      let μ := normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i)))
        (unitBridgeAvoidanceEvent (fun t => (f' t : EReal)) (fun _ => ⊤))
      let ν := normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i)))
        (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤))
      ∃ ξ : ProbabilityMeasure (Block m × Block m),
        ξ.toMeasure.fst=μ ∧ ξ.toMeasure.snd=ν ∧
        ξ.toMeasure (finiteBridgeNearOrder (m+1) r eNew)ᶜ ≤
          F*μ (tallUnitCompletedInitialCouplingEvent k m L D B β R S c f')ᶜ) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent l (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent u (fun _ => ⊤))
    ∀ π : ProbabilityMeasure (Block N × Block N),
    π.toMeasure.fst=μ → π.toMeasure.snd=ν →
    ∃ γ : ProbabilityMeasure (Block N × Block N),
      γ.toMeasure.fst=μ ∧ γ.toMeasure.snd=ν ∧
      γ.toMeasure (finiteBridgeNearOrder (N+1) r eNew)ᶜ ≤
        π.toMeasure Coldᶜ+
          F*μ (finiteBridgeInitialCouplingEvent k N (N+1) L D B β R S c)ᶜ := by
  intro μ ν π hπL hπR
  let Ef := unitBridgeAvoidanceEvent (n := N+1) l (fun _ => ⊤)
  let Eg := unitBridgeAvoidanceEvent (n := N+1) u (fun _ => ⊤)
  have hEf : MeasurableSet Ef := measurableSet_unitBridgeAvoidanceEvent hl continuous_const
  have hEg : MeasurableSet Eg := measurableSet_unitBridgeAvoidanceEvent hu continuous_const
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hQ
  let μP : ProbabilityMeasure (Block N) := ⟨μ,inferInstance⟩
  let νP : ProbabilityMeasure (Block N) := ⟨ν,inferInstance⟩
  let K := bridgeSubsetResamplingKernel (topBridgePick hTop)
    (fun i => brownianUnitBridgeFromTo (x i) (y i)) hEf
  let J := bridgeSubsetResamplingKernel (topBridgePick hTop)
    (fun i => brownianUnitBridgeFromTo (x i) (y i)) hEg
  have hInvL : K ∘ₘ μ=μ := bridgeSubsetResamplingKernel_invariant _ _ hEf
  have hInvR : J ∘ₘ ν=ν := bridgeSubsetResamplingKernel_invariant _ _ hEg
  let I := finiteBridgeInitialCouplingEvent k N (m+2) L D B β R S c
  have hI : MeasurableSet I := measurableSet_finiteBridgeInitialCouplingEvent ..
  let d (p : Block N) := F*K p Iᶜ
  have hd : Measurable d := measurable_const.mul (K.measurable_coe hI.compl)
  have hInt : (∫⁻ p,d p ∂μ)=F*μ Iᶜ := by
    rw [lintegral_const_mul F (K.measurable_coe hI.compl),
      invariantKernel_event_integral μ K hInvL hI.compl]
  have hFinite : (∫⁻ p,d p ∂μ) ≠ ∞ := by rw [hInt]; finiteness
  let Cnew := finiteBridgeNearOrder (N+1) r
    eNew
  have hLA : ∀ᵐ p ∂μ, p ∈ Ef ∧
      (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y :=
    (ae_cond_mem hEf).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hRA : ∀ᵐ p ∂ν, p ∈ Eg ∧
      (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y :=
    (ae_cond_mem hEg).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hLπ : ∀ᵐ z ∂π.toMeasure, z.1 ∈ Ef ∧
      (fun i => z.1 i unitTimeZero)=x ∧ (fun i => z.1 i unitTimeOne)=y := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun p : Block N => p ∈ Ef ∧
      (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y) measurable_fst.aemeasurable ?_
    change ∀ᵐ p ∂π.toMeasure.fst, _
    rw [hπL]
    exact hLA
  have hRπ : ∀ᵐ z ∂π.toMeasure, z.2 ∈ Eg ∧
      (fun i => z.2 i unitTimeZero)=x ∧ (fun i => z.2 i unitTimeOne)=y := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun p : Block N => p ∈ Eg ∧
      (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y) measurable_snd.aemeasurable ?_
    change ∀ᵐ p ∂π.toMeasure.snd, _
    rw [hπR]
    exact hRA
  have hStep : ∀ᵐ z ∂π.toMeasure, z ∈ Cold → ∃ γ : ProbabilityMeasure (Block N × Block N),
      γ.toMeasure.fst=K z.1 ∧ γ.toMeasure.snd=J z.2 ∧ γ.toMeasure Cnewᶜ ≤ d z.1 := by
    filter_upwards [hLπ,hRπ] with z hzL hzR hz
    let f' := z.1 (topBridgeLowerIndex hTop)
    let g' := z.2 (topBridgeLowerIndex hTop)
    have hP' := topBridge_resampling_acceptance_pos hTop x y hzL.1 hzL.2
    have hQ' := topBridge_resampling_acceptance_pos hTop x y hzR.1 hzR.2
    have hGap (t : UnitTime) : f' t-eOld ≤ g' t :=
      hLowerGap z hz t
    obtain ⟨ξ,hξL,hξR,hξ⟩ := hLocal f' g' hP' hQ' hGap
    obtain ⟨γ,hγL,hγR,hγ⟩ := exists_reattachedTopBridge_coupling hTop hr z.1 z.2
      eNew ξ hξL hξR
    have hK := bridgeSubsetResamplingKernel_top_formula hTop x y
      l hl hzL.1 hP'
    have hJ := bridgeSubsetResamplingKernel_top_formula hTop x y
      u hu hzR.1 hQ'
    have hFail := topBridgeResampling_ICE_failure (k := k) hTop x y l
      hl hzL.1 hzL.2 L D B β R S c
    refine ⟨γ,hγL.trans hK.symm,hγR.trans hJ.symm,?_⟩
    change γ.toMeasure (finiteBridgeNearOrder (N+1) r _)ᶜ ≤ F*K z.1 Iᶜ
    rw [hγ]
    exact hξ.trans_eq (congrArg (fun a : ℝ≥0∞ => F*a) hFail.symm)
  obtain ⟨γ,hγL,hγR,hγ⟩ := exists_coupling_improved_by_resampling μP νP π hπL hπR
    K J hInvL hInvR (isClosed_finiteBridgeNearOrder ..)
    hCold d hd hFinite hStep
  refine ⟨γ,hγL,hγR,hγ.trans ?_⟩
  change (∫⁻ p,d p ∂μ)+π.toMeasure Coldᶜ ≤ π.toMeasure Coldᶜ+
    F*μ (finiteBridgeInitialCouplingEvent k N (N+1) L D B β R S c)ᶜ
  rw [hInt,add_comm]
  apply add_le_add_right
  apply mul_le_mul_right
  exact measure_mono (compl_subset_compl.mpr
    (finiteBridgeInitialCouplingEvent_mono_rank (show m+2 ≤ N+1 by omega)))

theorem exists_topBridge_resampling_improvement
    {k m N r : ℕ} (hTop : m+1 < N+1) (hr : r ≤ m+1)
    (L D B β R S c eOld eNew : ℝ)
    {x y : Fin (N+1) → ℝ}
    (f g : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hLocal : ∀ f' g' : UnitPath,
      0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (f' t : EReal)) (fun _ => ⊤)) →
      0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤)) →
      (∀ t : UnitTime, f' t-eOld ≤ g' t) →
      let μ := normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i)))
        (unitBridgeAvoidanceEvent (fun t => (f' t : EReal)) (fun _ => ⊤))
      let ν := normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i)))
        (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤))
      ∃ ξ : ProbabilityMeasure (Block m × Block m),
        ξ.toMeasure.fst=μ ∧ ξ.toMeasure.snd=ν ∧
        ξ.toMeasure (finiteBridgeNearOrder (m+1) r eNew)ᶜ ≤
          2*μ (tallUnitCompletedInitialCouplingEvent k m L D B β R S c f')ᶜ) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    ∀ π : ProbabilityMeasure (Block N × Block N),
    π.toMeasure.fst=μ → π.toMeasure.snd=ν →
    ∃ γ : ProbabilityMeasure (Block N × Block N),
      γ.toMeasure.fst=μ ∧ γ.toMeasure.snd=ν ∧
      γ.toMeasure (finiteBridgeNearOrder (N+1) r eNew)ᶜ ≤
        π.toMeasure (finiteBridgeNearOrder (N+1) (m+2) eOld)ᶜ+
          2*μ (finiteBridgeInitialCouplingEvent k N (N+1) L D B β R S c)ᶜ := by
  intro μ ν π hπL hπR
  refine exists_topBridge_resampling_improvement_extendedWalls hTop hr L D B β R S c eOld eNew 2 (by norm_num)
    (fun t => (f t : EReal)) (fun t => (g t : EReal))
    (continuous_coe_real_ereal.comp f.continuous) (continuous_coe_real_ereal.comp g.continuous)
    (finiteBridgeNearOrder (N+1) (m+2) eOld) (isClosed_finiteBridgeNearOrder ..).measurableSet
    (fun z hz t => hz (topBridgeLowerIndex hTop) (by change m+1<m+2; omega) t)
    hP hQ hLocal π hπL hπR

end
end AggarwalHuang
