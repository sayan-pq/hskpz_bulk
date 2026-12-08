import AggarwalHuang.CriticalGapGeometry
import AggarwalHuang.RecenteringOnScale
import AggarwalHuang.RecenteringRankRigidity
import AggarwalHuang.RecenteringSummableAiryErrors
import AggarwalHuang.ThreePointEstimate

/-!
# Theorem 2.9 from the quantitative estimates

This theorem assembles the proof route of Sections 3.5 and 20.1. The
remaining estimates and existence of a stationary Airy law occur as
explicit hypotheses.
-/

namespace AggarwalHuang

open SixVertexJams SixVertexJams.LineEnsemble MeasureTheory

/-- The characterization follows from the fixed-parameter exterior bounds,
the two conditioned-bridge limits, the on-scale estimate, and Airy
endpoint rigidity in the normalizations of the paper. -/
theorem strongCharacterization_of_quantitativeEstimates
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hCritical : HasCriticalAiryGapLimit A)
    (hProp20 : HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry))
    (hExterior : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasFixedCriticalExterior (μ : Measure Ensemble))
    (hScale : ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
      HasParabolicDecay (μ : Measure Ensemble) → HasOnScaleEstimates (μ : Measure Ensemble)) :
    StrongCharacterization := by
  intro μ hGibbs hParabolic
  have hGap := airyGapMarginals_of_resampling hGibbs
    (hasResampledAiryGapLimits_of_criticalSteps (hExterior μ hGibbs hParabolic) hCritical)
  obtain ⟨C, _, c, hc, hTop⟩ := exists_threePointTopEstimate_of_gibbs hGibbs
  exact independentAffineAiryShift_of_prop20_inputs hA hGibbs hParabolic hGap hTop hc
    (hScale μ hGibbs hParabolic) (hasProp20AiryEndpointControl_of_stationaryLaw hA)
    (hasSummableAiryEndpointErrors_of_stationaryLaw hA) hProp20

end AggarwalHuang
