import AggarwalHuang.AiryGUEGapLimit
import AggarwalHuang.CharacterizationReduction
import AggarwalHuang.CoarseHolderFromBridge
import AggarwalHuang.CriticalCurvatureInput
import AggarwalHuang.CriticalDysonUniversality
import AggarwalHuang.GaussianMeshOrderedSweep
import AggarwalHuang.MediumScaleGibbs
import AggarwalHuang.NoWallGapEstimates
import AggarwalHuang.RecenteringSmallFloor
import AggarwalHuang.RecenteringGapEstimates
import AggarwalHuang.TallRectangleContinuum
import AggarwalHuang.WatermelonGapFromGUE

/-!
# Assembling the characterization from the outstanding bridge results
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

/-- The remaining hypotheses are the Airy law and its Gibbs property,
the critical exterior and gap results, and the gap bounds used in
the on-scale estimate. Proposition 20.1 follows from Airy Gibbs. -/
theorem strongCharacterization_of_bridgeEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hCritical : HasCriticalAiryGapLimit A)
    (hExterior : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedCriticalExterior (μ : Measure Ensemble))
    (hGapCoupling : HasLowerWallGapCoupling)
    (hGapBounds : HasSharpenedNoWallGapEstimates) :
    StrongCharacterization := by
  apply strongCharacterization_of_quantitativeEstimates hA hCritical
    (hasProp20BridgeLimit_of_Airy hA hAG) hExterior
  intro μ hGibbs _
  exact hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hGibbs)
    (hasRegularEstimates_of_brownianGibbs hGibbs)
    (hasGapEstimates_of_noWall hGibbs hGapCoupling hGapBounds)

/-- The characterization reduced to the global law, the critical
curvature estimate and the remaining gap comparisons. -/
theorem strongCharacterization_of_globalLawEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hCritical : HasCriticalAiryGapLimit A)
    (hGlobal : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasGlobalLawEstimates (μ : Measure Ensemble))
    (hCurvature : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasCriticalCurvatureEstimates (μ : Measure Ensemble))
    (hGapCoupling : HasLowerWallGapCoupling) (hGapBounds : HasSharpenedNoWallGapEstimates) :
    StrongCharacterization := by
  refine strongCharacterization_of_bridgeEstimates hA hAG hCritical ?_ hGapCoupling hGapBounds
  intro μ hG hP
  have hScale := hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hG)
    (hasRegularEstimates_of_brownianGibbs hG) (hasGapEstimates_of_noWall hG hGapCoupling hGapBounds)
  exact hasFixedCriticalExterior_of_globalLaw_and_curvature hG hP hScale
    (hGlobal μ hG hP) (hCurvature μ hG hP)

/-- The remaining global and spatial statistics and the deterministic
curvature theorem are enough for the critical exterior reduction. -/
theorem strongCharacterization_of_spatialEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hCritical : HasCriticalAiryGapLimit A)
    (hGlobal : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasGlobalLawEstimates (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapCoupling : HasLowerWallGapCoupling) (hGapBounds : HasSharpenedNoWallGapEstimates) :
    StrongCharacterization := by
  refine strongCharacterization_of_globalLawEstimates hA hAG hCritical hGlobal ?_ hGapCoupling hGapBounds
  intro μ hG hP
  exact hasCriticalCurvatureEstimates_of_normalized hG hP (hGlobal μ hG hP) (hSpatial μ hG hP) hCurvature

/-- The global law is supplied by the tall-rectangle profile theorem,
with the boundary conditions obtained from Theorem 3.8. -/
theorem strongCharacterization_of_tallRectangleEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hCritical : HasCriticalAiryGapLimit A)
    (hProfile : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleAiryProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapCoupling : HasLowerWallGapCoupling)
    (hGapBounds : HasSharpenedNoWallGapEstimates) : StrongCharacterization := by
  refine strongCharacterization_of_spatialEstimates hA hAG hCritical ?_ hSpatial
    hCurvature hGapCoupling hGapBounds
  intro μ hG hD
  have hScale := hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hG)
    (hasRegularEstimates_of_brownianGibbs hG) (hasGapEstimates_of_noWall hG hGapCoupling hGapBounds)
  exact hasGlobalLawEstimates_of_tallRectangleProfiles hG hD hScale (hProfile μ hG hD)

/-- The tall-rectangle hypothesis can be resolved into two-sided
quantile comparisons and the continuum edge expansion. -/
theorem strongCharacterization_of_continuumEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hCritical : HasCriticalAiryGapLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSharpenedNoWallGapEstimates) :
    StrongCharacterization :=
  strongCharacterization_of_tallRectangleEstimates hA hAG hCritical
    (fun μ hG hD => hasTallRectangleAiryProfiles_of_continuum (hContinuum μ hG hD))
    hSpatial hCurvature hasLowerWallGapCoupling hGapBounds

/-- The critical gap input splits into the lower bridge comparison
and the square-root case of Dyson edge universality. -/
theorem strongCharacterization_of_edgeEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hLower : HasCriticalGapLowerLimit A) (hDyson : HasSquareRootDysonUpperLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSharpenedNoWallGapEstimates) : StrongCharacterization :=
  strongCharacterization_of_continuumEstimates hA hAG
    (hasCriticalAiryGapLimit_of_lower_and_dyson hA hLower hDyson)
    hContinuum hSpatial hCurvature hGapBounds

/-- The reference watermelon supplies the lower critical gap estimate
from its fixed-time gap limit and its uniform wall rigidity. -/
theorem strongCharacterization_of_watermelonEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hWatermelonGap : HasCriticalWatermelonGapLimit A)
    (hWatermelonRigid : HasCriticalWatermelonFloorRigidity)
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSharpenedNoWallGapEstimates) : StrongCharacterization := by
  have hJoint := hasCriticalWatermelonJointApprox_of_limits hA hWatermelonGap hWatermelonRigid
  have hLower := hasCriticalGapLowerLimit_of_semicircleReference
    (hasCriticalSemicircleReferenceLimit_of_watermelonJoint hJoint)
  exact strongCharacterization_of_edgeEstimates hA hAG hLower hDyson
    hContinuum hSpatial hCurvature hGapBounds

/-- In the reference watermelon comparison, the one-time gap limit
can be supplied by standard GUE soft-edge convergence. -/
theorem strongCharacterization_of_GUEEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hGUE : HasStandardGUEGapLimit A)
    (hWatermelonRigid : HasCriticalWatermelonFloorRigidity)
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSharpenedNoWallGapEstimates) : StrongCharacterization :=
  strongCharacterization_of_watermelonEstimates hA hAG
    (hasCriticalWatermelonGapLimit_of_standardGUE hGUE)
    hWatermelonRigid hDyson hContinuum hSpatial hCurvature hGapBounds

/-- The fixed-time reference gaps follow from finite Hermite
convergence to the stationary Airy marginal. -/
theorem strongCharacterization_of_rigidityAndShapeEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hWatermelonRigid : HasCriticalWatermelonFloorRigidity)
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSharpenedNoWallGapEstimates) : StrongCharacterization :=
  strongCharacterization_of_GUEEstimates hA hAG
    (hasStandardGUEGapLimit_of_stationaryAiryLaw A hA)
    hWatermelonRigid hDyson hContinuum hSpatial hCurvature hGapBounds

/-- The no-wall gap input is supplied by the small-support Dyson
gap bound in Lemma 4.24. -/
theorem strongCharacterization_of_dysonAndShapeEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hWatermelonRigid : HasCriticalWatermelonFloorRigidity)
    (hDyson : HasSquareRootDysonUpperLimit A)
    (hContinuum : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallRectangleContinuumProfiles (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasSpatialRegularityEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedBridgeCurvature)
    (hGapBounds : HasSmallSupportDysonGapBounds) : StrongCharacterization :=
  strongCharacterization_of_rigidityAndShapeEstimates hA hAG hWatermelonRigid hDyson
    hContinuum hSpatial hCurvature (hasSharpenedNoWallGapEstimates_of_smallSupportDyson hGapBounds)

end AggarwalHuang
