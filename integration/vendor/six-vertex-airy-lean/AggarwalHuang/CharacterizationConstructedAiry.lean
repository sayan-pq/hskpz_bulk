import AggarwalHuang.AiryIndependentBrownianGibbs
import AggarwalHuang.CharacterizationHydrodynamicReduction
import AggarwalHuang.SpatialFixedTimeReduction
import AggarwalHuang.TallRectangleFullLocation
import AggarwalHuang.TallRectangleHolderMesh
import AggarwalHuang.TallDensityToHolder
import AggarwalHuang.DysonClosedStartUpperLimit
import AggarwalHuang.TallHolderToDensitySnapshot
import AggarwalHuang.CurvatureLocalReduction
import AggarwalHuang.TallPreliminaryUpperCoupling

/-!
# Characterization using the Airy ensemble constructed in this package
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

theorem strongCharacterization_of_remainingEstimates
    (hDyson : ∀ A : ProbabilityMeasure Ensemble,
      Airy.IsStationaryAiryLaw (A : Measure Ensemble) → HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hRemoval : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallUpperBoundaryRemovalEstimate (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact strongCharacterization_of_continuumAndDysonEstimates hA hAG (hDyson A hA) hDysonGaps
    hLimit hEdge (fun μ hG hD =>
      hasTallBoundaryRemovalEstimate_of_upper hG.2.1 (hRemoval μ hG hD)) hSpatial hCurvature

theorem strongCharacterization_of_preliminaryCouplingAndEstimates
    (hDyson : ∀ A : ProbabilityMeasure Ensemble,
      Airy.IsStationaryAiryLaw (A : Measure Ensemble) → HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hHolder : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallImprovedHolderEstimate (μ : Measure Ensemble))
    (hLoc : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallPathLocationEstimate (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact strongCharacterization_of_continuumAndDysonEstimates hA hAG (hDyson A hA) hDysonGaps
    hLimit hEdge (fun μ hG hD => hasTallBoundaryRemovalEstimate_of_preliminary hG
      (hHolder μ hG hD) (hLoc μ hG hD) hPre) hSpatial hCurvature

theorem strongCharacterization_of_preliminaryCouplingAndQuantileEstimates
    (hDyson : ∀ A : ProbabilityMeasure Ensemble,
      Airy.IsStationaryAiryLaw (A : Measure Ensemble) → HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hHolder : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallImprovedHolderEstimate (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  refine strongCharacterization_of_continuumAndDysonEstimates hA hAG (hDyson A hA) hDysonGaps
    hLimit hEdge (fun μ hG hD => hasTallBoundaryRemovalEstimate_of_preliminary_and_Airy hG hA hAG
      (hHolder μ hG hD) hPre) ?_ hCurvature
  intro μ hG hD
  have hGap := hasSharpenedNoWallGapEstimates_of_smallSupportDyson hDysonGaps
  have hScale := hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hG)
    (hasRegularEstimates_of_brownianGibbs hG)
    (hasGapEstimates_of_noWall hG hasLowerWallGapCoupling hGap)
  exact hasSpatialRegularityEstimates_of_quantileEstimates hScale (hSpatial μ hG hD)

theorem strongCharacterization_of_densityAndQuantileEstimates
    (hDyson : ∀ A : ProbabilityMeasure Ensemble,
      Airy.IsStationaryAiryLaw (A : Measure Ensemble) → HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hHD : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensity (μ : Measure Ensemble))
    (hDH : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallDensityToHolder (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact strongCharacterization_of_preliminaryCouplingAndQuantileEstimates hDyson hDysonGaps
    hLimit hEdge (fun μ hG hD => hasTallImprovedHolderEstimate_of_density_steps_and_Airy hG hA hAG
      (hHD μ hG hD) (hDH μ hG hD)) hPre hSpatial hCurvature

theorem strongCharacterization_of_holderToDensityAndQuantileEstimates
    (hDyson : ∀ A : ProbabilityMeasure Ensemble,
      Airy.IsStationaryAiryLaw (A : Measure Ensemble) → HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hHD : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensity (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact strongCharacterization_of_preliminaryCouplingAndQuantileEstimates hDyson hDysonGaps
    hLimit hEdge (fun μ hG hD => hasTallImprovedHolderEstimate_of_density_steps_and_Airy hG hA hAG
      (hHD μ hG hD) (hasTallDensityToHolder_of_Airy hG hA hAG)) hPre hSpatial hCurvature

theorem strongCharacterization_of_continuumCouplingAndQuantileEstimates
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hHD : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensity (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization :=
  strongCharacterization_of_holderToDensityAndQuantileEstimates
    (fun _ hA => hasSquareRootDysonUpperLimit_of_Airy hA) hDysonGaps hLimit hEdge hHD hPre hSpatial hCurvature

theorem strongCharacterization_of_profileSnapshotsAndContinuumEstimates
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hSnap : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensitySnapshots (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  obtain ⟨A,hA,hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact strongCharacterization_of_preliminaryCouplingAndQuantileEstimates
    (fun _ hA => hasSquareRootDysonUpperLimit_of_Airy hA) hDysonGaps hLimit hEdge
    (fun μ hG hD => hasTallImprovedHolderEstimate_of_snapshots_and_Airy hG hA hAG (hSnap μ hG hD))
    hPre hSpatial hCurvature

theorem strongCharacterization_of_localProfileAndContinuumEstimates
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hSnap : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensitySnapshots (μ : Measure Ensemble))
    (hPre : HasTallPreliminaryUpperCoupling)
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedLocalBridgeCurvature) : StrongCharacterization :=
  strongCharacterization_of_profileSnapshotsAndContinuumEstimates hDysonGaps hLimit hEdge hSnap
    hPre hSpatial (hasNormalizedBridgeCurvature_of_local hCurvature)

theorem strongCharacterization_of_continuumAndLocalEstimates
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hSnap : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensitySnapshots (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedLocalBridgeCurvature) : StrongCharacterization :=
  strongCharacterization_of_localProfileAndContinuumEstimates hDysonGaps hLimit hEdge hSnap
    hasTallPreliminaryUpperCoupling hSpatial hCurvature

end AggarwalHuang
