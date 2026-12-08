import AggarwalHuang.CharacterizationBridgeReduction
import AggarwalHuang.CriticalWatermelonRigidity
import AggarwalHuang.TallRectangleInnerLocation

/-!
# Characterization from the Dyson and hydrodynamic inputs
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

theorem hasCriticalGapLowerLimit_of_stationaryAiryLaw
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) :
    HasCriticalGapLowerLimit A :=
  hasCriticalGapLowerLimit_of_semicircleReference
    (hasCriticalSemicircleReferenceLimit_of_watermelonJoint
      (hasCriticalWatermelonJointApprox_of_limits hA
        (hasCriticalWatermelonGapLimit_of_standardGUE
          (hasStandardGUEGapLimit_of_stationaryAiryLaw A hA))
        hasCriticalWatermelonFloorRigidity))

theorem strongCharacterization_of_hydrodynamicAndDysonEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hInner : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallInnerLocationEstimate (μ : Measure Ensemble))
    (hRemoval : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallBoundaryRemovalEstimate (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization := by
  have hGap := hasSharpenedNoWallGapEstimates_of_smallSupportDyson hDysonGaps
  refine strongCharacterization_of_spatialEstimates hA hAG
    (hasCriticalAiryGapLimit_of_lower_and_dyson hA
      (hasCriticalGapLowerLimit_of_stationaryAiryLaw hA) hDyson)
    ?_ hSpatial hCurvature hasLowerWallGapCoupling hGap
  intro μ hG hDecay
  have hScale := hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hG)
    (hasRegularEstimates_of_brownianGibbs hG)
    (hasGapEstimates_of_noWall hG hasLowerWallGapCoupling hGap)
  exact hasGlobalLawEstimates_of_continuum_removal hG hDecay hScale hLimit hEdge
    (hInner μ hG hDecay) (hRemoval μ hG hDecay)

theorem strongCharacterization_of_continuumAndDysonEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hDysonGaps : HasSmallSupportDysonGapBounds)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hRemoval : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallBoundaryRemovalEstimate (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature) : StrongCharacterization :=
  strongCharacterization_of_hydrodynamicAndDysonEstimates hA hAG hDyson hDysonGaps hLimit hEdge
    (fun _ hG _ => hasTallInnerLocationEstimate_of_Airy hG hA hAG) hRemoval hSpatial hCurvature

end AggarwalHuang
