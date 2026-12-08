import AggarwalHuang.CharacterizationSmallSupportCompleted
import AggarwalHuang.TallBridgeHydrodynamicLimit
import AggarwalHuang.TallEdgeSection9And10
import AggarwalHuang.TallHolderToDensitySnapshotsUnconditional
import AggarwalHuang.SpatialFixedTimeUnconditional
import AggarwalHuang.CurvatureProposition172
import AggarwalHuang.CurvatureScaling

/-!
# Unconditional Strong Characterization for the Airy Line Ensemble

This module assembles the five unconditionally proved inputs of
`strongCharacterization_of_continuumAndLocalProfileEstimates` to obtain unconditional proofs of:

- **Theorem 2.9** (`strongCharacterization`): every Brownian Gibbs line ensemble of diffusion one
  satisfying the parabolic decay assumption is an independent affine shift of the parabolic Airy
  line ensemble.
- **Corollary 2.11(1)** (`characterization_atCurvature`): the general-curvature affine
  characterization for arbitrary positive curvature `σ > 0`.
- **Corollary 2.11(2)** (`characterization_atSlope`, `zeroSlopeCharacterization`,
  `characterization_atCurvatureAndSlope`): removal of the random slope under sublinear tails or a
  tight parabola.
- **Six-vertex specialization** (`sixVertexCharacterization`): the exact product-law characterization
  at zero slope and reference curvature `1 / √2`.

All theorems in this file depend strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

/-- **Theorem 2.9 of Aggarwal–Huang (arXiv:2308.11908v2):**
Every diffusion-one Brownian Gibbs line ensemble satisfying parabolic decay is an independent
affine shift of the parabolic Airy line ensemble. -/
theorem strongCharacterization : StrongCharacterization :=
  strongCharacterization_of_continuumAndLocalProfileEstimates
    hasTallFixedBridgeLimits
    hasCenteredTallEdge
    hasTallHolderToDensitySnapshots_of_gibbs
    (fun _ hG _ => hasFixedTimeSpatialQuantileEstimates_of_brownianGibbs hG)
    hasNormalizedLocalBridgeCurvature

/-- **Corollary 2.11(2) at reference curvature `1 / √2` and prescribed slope:** -/
theorem characterization_atSlope (μ : ProbabilityMeasure Ensemble) (slope : ℝ)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTail : HasSublinearTails (μ : Measure Ensemble) (parabolicResidual slope)) :
    HasIndependentAiryShiftAtSlope (μ : Measure Ensemble) slope :=
  characterization_atSlope_of_strongCharacterization strongCharacterization μ slope hGibbs hTail

/-- **Corollary 2.11(2) at reference curvature `1 / √2` and zero slope (tight parabola):** -/
theorem zeroSlopeCharacterization (μ : ProbabilityMeasure Ensemble)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTight : HasTightParabola (μ : Measure Ensemble)) :
    HasIndependentAiryShiftAtSlope (μ : Measure Ensemble) 0 :=
  zeroSlopeCharacterization_of_strongCharacterization strongCharacterization μ hGibbs hTight

/-- **Six-vertex specialization of Corollary 2.11(2):** -/
theorem sixVertexCharacterization (μ : ProbabilityMeasure Ensemble)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTight : HasTightParabola (μ : Measure Ensemble)) :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ C : ProbabilityMeasure ℝ, (μ : Measure Ensemble) =
        ((A : Measure Ensemble).prod (C : Measure ℝ)).map
          (fun z i => (Real.sqrt 2)⁻¹ • (z.1 i - parabola) + ContinuousMap.const ℝ z.2) :=
  sixVertexCharacterization_of_strongCharacterization strongCharacterization μ hGibbs hTight

/-- **Corollary 2.11(1) at arbitrary positive curvature `σ > 0`:** -/
theorem characterization_atCurvature (μ : ProbabilityMeasure Ensemble)
    {σ : ℝ} (hσ : 0 < σ) (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hDecay : HasCurvedParabolicDecay σ (μ : Measure Ensemble)) :
    HasRescaledIndependentAffineAiryShift (curvatureScale σ) (μ : Measure Ensemble) :=
  characterization_atCurvature_of_strongCharacterization strongCharacterization μ hσ hGibbs hDecay

/-- **Corollary 2.11(2) at arbitrary positive curvature `σ > 0` and prescribed slope:** -/
theorem characterization_atCurvatureAndSlope (μ : ProbabilityMeasure Ensemble)
    {σ : ℝ} (hσ : 0 < σ) (slope : ℝ) (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTail : HasSublinearTails (μ : Measure Ensemble) (curvedResidual σ slope)) :
    HasRescaledIndependentAiryShiftAtSlope (curvatureScale σ) slope (μ : Measure Ensemble) :=
  characterization_atCurvatureAndSlope_of_strongCharacterization strongCharacterization
    μ hσ slope hGibbs hTail

end AggarwalHuang
