import SixVertexJams.BrownianEdgeIdentification
import AHAggarwalHuangTransfer
import HalfSpaceKPZ.Polymer.AiryRankedShiftRecognition
import HalfSpaceKPZ.Polymer.HermiteTopBlockActualGibbs
import Lean.Util.CollectAxioms

open Lean MeasureTheory Set Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

open SixVertexJams.LineEnsemble

theorem sixVertexVarianceTwoCharacterization : SixVertexVarianceTwoCharacterization := by
  intro μ hG hT
  exact SixVertexJams.LineEnsemble.exists_parabolicAiryShift_of_gibbs μ hG hT

/-- The six-vertex determinantal predicate specifies the canonical Airy path law. -/
theorem stationaryAiryLaw_iff_eq_airyRankedContinuousPathLaw
    {μ : Measure Ensemble} :
    SixVertexJams.Airy.IsStationaryAiryLaw μ ↔ μ = airyRankedContinuousPathLaw := by
  refine ⟨stationaryAiryLaw_eq_airyRankedContinuousPathLaw, ?_⟩
  rintro rfl
  let P : ProbabilityMeasure Ensemble := ⟨parabolicAiryRankedPathLaw, inferInstance⟩
  have hG : HasBrownianGibbs 2 P.toMeasure :=
    hasBrownianGibbs_two_of_nearestBlockGibbs ae_parabolicAiryRankedPathLaw_strict_order
      (parabolicAiryConsecutiveBlockNearestBrownianGibbs_of_top parabolicAiryTopBlockBrownianGibbs)
  have hT : HasTightParabolicTop P.toMeasure := by
    apply hasTightParabolicTop_of_restored_marginals _ gueTracyWidomMeasure
    intro t
    change parabolicAiryRankedPathLaw.map (fun f => f 0 t + t ^ 2) = _
    rw [map_parabolicAiryRankedPathLaw_add_square_eq_at_zero]
    exact parabolicAiryRankedPathLaw_map_origin
  obtain ⟨A, hA, _, _⟩ := sixVertexVarianceTwoCharacterization P hG hT
  rwa [← stationaryAiryLaw_eq_airyRankedContinuousPathLaw hA]

theorem theorem1_3
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ :=
  theorem1_3_of_sixVertex sixVertexVarianceTwoCharacterization R β hβ₀ hβ μ hμ

/-- The continuous Robin SHE versions required to express the convergence
are supplied by their existence theorem. -/
theorem theorem1_3_exists_version
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    ∃ R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0),
      BulkKPZConvergenceToLandscape R β μ := by
  let R := fun α => Classical.choice (nonempty_continuousSHEVersion_robin α)
  exact ⟨R, theorem1_3 R β hβ₀ hβ μ hμ⟩

#print axioms theorem1_3
#print axioms theorem1_3_exists_version

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``sixVertexVarianceTwoCharacterization, ``stationaryAiryLaw_iff_eq_airyRankedContinuousPathLaw,
      ``theorem1_3, ``theorem1_3_exists_version] do
    let used ← Lean.collectAxioms decl
    let unexpected := used.filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "{decl} uses unexpected axioms {unexpected}"
  logInfo "The AHCHAR transfer, Airy law equivalence, and both formulations of Theorem 1.3 passed the axiom audit."


end HalfSpaceKPZ.Polymer
