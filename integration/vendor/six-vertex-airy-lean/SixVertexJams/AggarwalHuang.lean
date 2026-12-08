import SixVertexJams.AiryKernel
import AggarwalHuang.CharacterizationCompleted
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Aggarwal–Huang characterization (unconditionally proved)

This file bridges the six-vertex formalization with the unconditional proof of
Corollary 2.11(2) of Aggarwal–Huang, arXiv:2308.11908v2, specialized to quadratic
coefficient `1 / √2`, slope zero, and diffusion one (Theorem 6.6 of the six-vertex
manuscript), proved in `AggarwalHuang.CharacterizationCompleted.sixVertexCharacterization`.
The Airy law in the conclusion is specified by the extended Airy kernel in
`AiryKernel.lean`. Independence is represented by the explicit product measure.
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory

noncomputable section

def parabolaPath : Probe.ContinuousPath := ⟨fun t : ℝ => t ^ 2, continuous_id.pow 2⟩

def scaledParabolicAiryShift (z : Ensemble × ℝ) : Ensemble :=
  fun i => (Real.sqrt 2)⁻¹ • (z.1 i - parabolaPath) + ContinuousMap.const ℝ z.2

theorem measurable_scaledParabolicAiryShift : Measurable scaledParabolicAiryShift := by
  apply measurable_pi_lambda
  intro i
  have hf : Measurable (fun z : Ensemble × ℝ => z.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hs : Measurable (fun z : Ensemble × ℝ => ContinuousMap.const ℝ z.2) :=
    ContinuousMap.continuous_const'.measurable.comp measurable_snd
  exact ((measurable_const (a := (Real.sqrt 2)⁻¹)).smul (hf.sub measurable_const)).add hs

/-- Aggarwal–Huang, Corollary 2.11(2) at diffusion one and zero slope,
proved unconditionally via `AggarwalHuang.sixVertexCharacterization`. -/
theorem aggarwalHuang_characterization (μ : ProbabilityMeasure Ensemble)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTight : HasTightParabola (μ : Measure Ensemble)) :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ C : ProbabilityMeasure ℝ, (μ : Measure Ensemble) =
        ((A : Measure Ensemble).prod (C : Measure ℝ)).map scaledParabolicAiryShift :=
  _root_.AggarwalHuang.sixVertexCharacterization μ hGibbs hTight

end

end SixVertexJams.LineEnsemble
