module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterAnchoredTop
public import HalfSpaceKPZ.Polymer.LandscapeBrownianMarkedAnchoredRow
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetColumnEnvelope
public import HalfSpaceKPZ.Polymer.BrownianRectangleColumnEnvelope

/-! # Ranked cluster identification from marked stationary increments -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Matching the Brownian input mark and the centered stationary output
at finite target sets identifies an actual ranked KPZ cluster. The
reference can be a Brownian rectangle cluster obtained without the
eventual Airy-sheet last-passage identities. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_cluster_markedBrownian
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hτ n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    {σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hσ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 σ))
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {ν : ProbabilityMeasure RectangleSheetPaths}
    (hν : Tendsto (standardBrownianRectangleSheetLaw ∘ u) atTop (𝓝 ν)) (b : ℝ)
    (hSame : ∀ (k : ℕ) (y : Fin k → ℝ),
      (brownianPathPairLaw.prod σ.toMeasure).map (landscapeBrownianMarkedIncrementRewards b y) =
      (brownianPathPairLaw.prod ν.toMeasure).map (landscapeBrownianMarkedIncrementRewards b y)) :
    μ = parabolicAiryRankedProbabilityLaw := by
  have hActual : σ.map landscapeOriginRow = μ.map (fun f ↦ f 0) := by
    have hFromSheet := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hσ
      continuous_landscapeOriginRow
    have hFromRank := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      (continuous_apply (0:ℕ))
    have hFinite (n : ℕ) : ((whiteNoiseLaw.map (Y n)).toProbabilityMeasure.map landscapeOriginRow) =
        (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
      change (whiteNoiseLaw.map (Y n)).map landscapeOriginRow =
        (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map (fun f ↦ f 0)
      rw [Measure.map_map continuous_landscapeOriginRow.measurable (mY n),
        Measure.map_map (measurable_pi_apply _) (measurable_oyLargeDurationRankedPaths _)]
      apply Measure.map_congr
      filter_upwards [hY n,ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G n) F] with ω hω hGω
      ext y
      exact (hω (0,y)).trans (hGω y).symm
    exact tendsto_nhds_unique (hFromSheet.congr hFinite) hFromRank
  have hReference : ν.map landscapeOriginRow = parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0) := by
    have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      (continuous_brownianRectangleRow (0:ℝ))
    have h₂ := (tendsto_standardBrownianRectangleSheetLaw_row 0).comp hu
    have hEq := tendsto_nhds_unique h₁ h₂
    have hRow : brownianRectangleRow 0 = landscapeOriginRow := rfl
    have hTop : shiftedTopPath 0 = fun f : ℕ → C(ℝ,ℝ) ↦ f 0 := by
      funext f
      ext x
      simp [shiftedTopPath]
    have hAiry : parabolicAiryRankedPathLaw.toProbabilityMeasure = parabolicAiryRankedProbabilityLaw := by
      apply ProbabilityMeasure.toMeasure_injective
      rfl
    rwa [hRow,hTop,hAiry] at hEq
  have hShapeActual (y : ℝ) := ae_landscapeUnitSheetColumn_quadratic_of_tendsto
    F mF (fullSHEAiryCrossoverLaw F) τ hτ hScale Y mY hY σ hσ y
  have hShapeRef (y : ℝ) := ae_brownianRectangleColumn_quadratic_of_tendsto hu hν y
  have hAnchor := map_anchoredLandscapeOriginRow_eq_of_brownianMarkedIncrementRewards_eq b σ ν
    (by norm_num : 0 < (1/4:ℝ))
    (fun y ↦ (hShapeActual y).mono fun f ⟨K,hK⟩ ↦ ⟨K,fun x ↦ by linarith only [hK x]⟩)
    (fun y ↦ (hShapeRef y).mono fun f ⟨K,hK⟩ ↦ ⟨K,fun x ↦ by linarith only [hK x]⟩) hSame
  rw [hActual,hReference] at hAnchor
  exact eq_parabolicAiryRankedProbabilityLaw_of_cluster_anchoredTop F mF τ hτ hScale G hμ hAnchor

end HalfSpaceKPZ.Polymer
