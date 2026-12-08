import AggarwalHuang.CharacterizationConstructedAiry
import AggarwalHuang.SmallSupportDysonGapTheorem

/-!
# Characterization after the small-support count and gap estimates

The actual small-source mean and variance estimates discharge the
fixed-time Dyson gap input in the characterization reduction.  The
remaining hypotheses specify the continuum and local-profile work.
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

theorem strongCharacterization_of_continuumAndLocalProfileEstimates
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hSnap : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasTallHolderToDensitySnapshots (μ : Measure Ensemble))
    (hSpatial : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble))
    (hCurvature : HasNormalizedLocalBridgeCurvature) : StrongCharacterization :=
  strongCharacterization_of_continuumAndLocalEstimates hasSmallSupportDysonGapBounds
    hLimit hEdge hSnap hSpatial hCurvature

end AggarwalHuang
