module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterPairDecay
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
public import HalfSpaceKPZ.Polymer.AirySheetEmpiricalUniqueness

/-! # Identification of a ranked KPZ limit from its anchored top profile -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem measurable_restoredTopProfile : Measurable (fun (f : C(ℝ,ℝ)) (y : ℝ) ↦ f y+y^2) :=
  Measurable.of_eval fun y ↦ (ContinuousMap.measurable_eval y).add_const (y^2)

private theorem tendsto_rankedTopProfile_empirical_of_restoredTop
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (b : ℝ)
    (h : Tendsto (fun n : ℕ ↦ ∫ f, ((∑ j ∈ Finset.range n,
      (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
      ∂(μ.toMeasure.map stationaryTopLineOfParabolicEnsemble)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ f, ((∑ j ∈ Finset.range n,
      (airyTopLineBelowIndicator b j (fun y ↦ f y+y^2)-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
      ∂(μ.map (fun p ↦ p 0)).toMeasure) atTop (𝓝 0) := by
  refine h.congr fun n ↦ ?_
  let E (f : ℝ → ℝ) := ((∑ j ∈ Finset.range n,
    (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
  let R (f : C(ℝ,ℝ)) (y : ℝ) := f y+y^2
  have mI (j : ℕ) : Measurable (airyTopLineBelowIndicator b j) := by
    unfold airyTopLineBelowIndicator airyTopLineBelow
    exact measurable_const.indicator (measurableSet_le (measurable_pi_apply (j:ℝ)) measurable_const)
  have mE : Measurable E := ((Finset.measurable_fun_sum _ fun j _ ↦
    (mI j).sub_const (cdf gueTracyWidomMeasure b)).div_const (n:ℝ)).pow_const 2
  change (∫ f, E f ∂(μ.toMeasure.map stationaryTopLineOfParabolicEnsemble)) =
    ∫ f, E (R f) ∂(μ.map (fun p ↦ p 0)).toMeasure
  rw [← integral_map measurable_restoredTopProfile.aemeasurable mE.aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_restoredTopProfile (measurable_pi_apply (0:ℕ))]
  rfl

/-- The level of a ranked KPZ cluster is fixed by its anchored top law.
Once that law is Airy, the whole ranked cluster is canonical Airy. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_cluster_anchoredTop
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hTop : (μ.map (fun f ↦ f 0)).map anchoredTopProfile =
      (parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)).map anchoredTopProfile) :
    μ = parabolicAiryRankedProbabilityLaw := by
  have h₁ (b : ℝ) := tendsto_rankedTopProfile_empirical_of_restoredTop μ b
    (tendsto_oyLargeDurationRankedProbabilityLaw_cluster_top_empirical_meanSquare
      F mF (fullSHEAiryCrossoverLaw F) τ hτ hScale G hμ b)
  have h₂ (b : ℝ) := tendsto_rankedTopProfile_empirical_of_restoredTop parabolicAiryRankedProbabilityLaw b
    (by
      change Tendsto (fun n : ℕ ↦ ∫ f, ((∑ j ∈ Finset.range n,
        (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
        ∂(parabolicAiryRankedPathLaw.map stationaryTopLineOfParabolicEnsemble)) atTop (𝓝 0)
      rw [parabolicAiryRankedPathLaw_map_stationaryTopLine]
      exact tendsto_airyTopLineEmpiricalCDF_meanSquare b)
  have hTopLaw := eq_of_anchoredTopProfile_laws_and_empiricalCDF _ _ hTop h₁ h₂
  obtain ⟨hOrder,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply eq_parabolicAiryRankedPathLaw_of_hardGibbs_topLaw (fun x ↦ hOrder.mono fun _ h ↦ h x) hGibbs
  exact congrArg ProbabilityMeasure.toMeasure hTopLaw

/-- The actual full ranked KPZ convergence is equivalent to convergence
of its top path after subtracting its value at the origin. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_iff_anchoredTopProfile
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
        (𝓝 parabolicAiryRankedProbabilityLaw) ↔
      Tendsto (fun n ↦ ((oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0)).map
        anchoredTopProfile) atTop
        (𝓝 ((parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)).map anchoredTopProfile)) := by
  constructor
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_apply (0:ℕ)))
      continuous_anchoredTopProfile
  · intro h
    let P (n : ℕ) := oyLargeDurationRankedProbabilityLaw (G n)
    have hK : IsCompact (closure (range P)) := by
      apply isCompact_closure_of_isTightMeasureSet
      convert isTightMeasureSet_oyLargeDurationRankedPaths F mF τ hτ hScale G
        (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n)) using 1
      ext ν
      constructor
      · rintro ⟨p,⟨n,rfl⟩,rfl⟩
        exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩
        exact ⟨P n,mem_range_self n,rfl⟩
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))
    intro μ _ hμ
    obtain ⟨u,hu,hU⟩ := hμ.tendsto_subseq
    have hProjected := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU (continuous_apply (0:ℕ)))
      continuous_anchoredTopProfile
    have hEq := tendsto_nhds_unique hProjected (h.comp hu.tendsto_atTop)
    exact eq_parabolicAiryRankedProbabilityLaw_of_cluster_anchoredTop F mF (τ ∘ u) (fun n ↦ hτ (u n))
      (hScale.comp hu.tendsto_atTop) (fun n ↦ G (u n)) hU hEq

/-- The scalar compact initial-profile premise is equivalent to the
compact-open limit of the actual narrow-wedge increment profile. -/
theorem fullSHECompactLipschitzInitialProfileLaw_iff_anchoredTopProfile
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    FullSHECompactLipschitzInitialProfileLaw F τ hτ ↔
      Tendsto (fun n ↦ ((oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0)).map
        anchoredTopProfile) atTop
        (𝓝 ((parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)).map anchoredTopProfile)) := by
  rw [← tendsto_oyLargeDurationRankedProbabilityLaw_iff_anchoredTopProfile F mF τ hτ hScale G]
  refine ⟨tendsto_oyLargeDurationRankedProbabilityLaw_of_compactLipschitzInitialProfiles F mF τ hτ hScale G,?_⟩
  intro h
  let X (n : ℕ) (ω : NoiseTests → ℝ) := oyLargeDurationRankedPaths (G n) ω 0
  have mX (n : ℕ) : Measurable (X n) :=
    (measurable_pi_apply (0:ℕ)).comp (measurable_oyLargeDurationRankedPaths _)
  have hTop := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_apply (0:ℕ))
  rw [map_parabolicAiryRankedProbabilityLaw_top] at hTop
  have hD : TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw)
      (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)) := by
    refine ⟨fun n ↦ (mX n).aemeasurable,measurable_id.aemeasurable,?_⟩
    have hEq (n : ℕ) : (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0) =
        (whiteNoiseLaw.map (X n)).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map (fun f ↦ f 0) =
        whiteNoiseLaw.map (X n)
      exact Measure.map_map (measurable_pi_apply (0:ℕ)) (measurable_oyLargeDurationRankedPaths _)
    have hL : ((parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)).map id).toProbabilityMeasure =
        parabolicAiryTopLinePathProbability := ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hEq,hL] using hTop
  intro L R hLR p _
  exact fullSHEInitialContinuousProfileLimit_of_narrowWedgeProfile F mF τ hτ hScale X mX
    (fun n ↦ ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G n) F) hD hLR p

end HalfSpaceKPZ.Polymer
