import AHAiryCountLaw
import AHGibbs
import HalfSpaceKPZ.Polymer.KPZTheorem13

/-! # Transferring the variance-two characterization to half-space KPZ -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

open SixVertexJams.LineEnsemble

/-- Subtract the parabola and apply the same vertical shift to every rank. -/
def stationaryAiryShift (p : Ensemble × ℝ) : Ensemble :=
  fun i ↦ p.1 i - ⟨fun t ↦ t^2,continuous_id.pow 2⟩ + ContinuousMap.const ℝ p.2

/-- The variance-two statement supplied by the six-vertex characterization. -/
def SixVertexVarianceTwoCharacterization : Prop :=
  ∀ μ : ProbabilityMeasure Ensemble,
    HasBrownianGibbs 2 μ.toMeasure →
    HasTightParabolicTop μ.toMeasure →
    ∃ A : ProbabilityMeasure Ensemble, SixVertexJams.Airy.IsStationaryAiryLaw A.toMeasure ∧
      ∃ C : ProbabilityMeasure ℝ, μ.toMeasure = (A.toMeasure.prod C.toMeasure).map stationaryAiryShift

/-- The variance-two characterization in the six-vertex path coordinates
implies the tight-top characterization used in the KPZ convergence proof. -/
theorem aggarwalHuangTightTop_of_sixVertex
    (hAH : SixVertexVarianceTwoCharacterization) :
    AggarwalHuangTightTopCharacterization := by
  intro μ hOrder hG hT
  obtain ⟨A,hA,C,hC⟩ := hAH μ (hasBrownianGibbs_two_of_nearestBlockGibbs hOrder hG) hT
  refine ⟨C,?_⟩
  rw [stationaryAiryLaw_eq_airyRankedContinuousPathLaw hA] at hC
  rw [hC,parabolicAiryRankedPathLaw_eq_map]
  rw [show (airyRankedContinuousPathLaw.map parabolicAiryRankedPathShift).prod C.toMeasure =
      (airyRankedContinuousPathLaw.prod C.toMeasure).map (Prod.map parabolicAiryRankedPathShift id) from by
    simpa only [Measure.map_id] using Measure.map_prod_map airyRankedContinuousPathLaw C.toMeasure
      measurable_parabolicAiryRankedPathShift measurable_id]
  have hm : Measurable (fun p : Ensemble × ℝ ↦ rankedAiryAffineShift (p.1,(0,p.2))) :=
    measurable_rankedAiryAffineShift.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [Measure.map_map hm (measurable_parabolicAiryRankedPathShift.prodMap measurable_id)]
  congr 1
  funext p i
  ext t
  change p.1 i t-t^2+p.2 = parabolicAiryRankedPathShift p.1 i t + ((0:ℝ)*t+p.2)
  rw [parabolicAiryRankedPathShift_apply,zero_mul,zero_add]

/-- The KPZ theorem in terms of the six-vertex variance-two characterization. -/
theorem theorem1_3_of_sixVertex
    (hAH : SixVertexVarianceTwoCharacterization)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ :=
  theorem1_3_of_aggarwalHuang_tightTop (aggarwalHuangTightTop_of_sixVertex hAH) R β hβ₀ hβ μ hμ

end HalfSpaceKPZ.Polymer
