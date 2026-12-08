import AHPortCompat
import AggarwalHuang.Characterization
import AggarwalHuang.GapObservations

/-!
# The reduction in Section 3.5

This module separates the two analytic inputs to the proof of Theorem 2.9
from the probability step. The first input is a family of
high-probability exterior events on which conditional Gibbs gap tails
converge. The second is the implication from fixed-time gap equality to
the independent affine mixture.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The first `k` adjacent gaps of the Airy point process at time zero. -/
def airyGapLaw (A : ProbabilityMeasure Ensemble) (k : ℕ) : Measure (Fin k → ℝ) :=
  gapObservationLaw (A : Measure Ensemble) 1 0 k

instance airyGapLaw_isProbabilityMeasure (A : ProbabilityMeasure Ensemble) (k : ℕ) :
    IsProbabilityMeasure (airyGapLaw A k) :=
  Measure.isProbabilityMeasure_map (measurable_gapObservation 1 0 k).aemeasurable

/-- Equality of all fixed-time gap vectors after changing from the
diffusion-one convention to the stationary Airy heights. -/
def HasAiryGapMarginals (μ : Measure Ensemble) (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (t : ℝ) (k : ℕ), gapObservationLaw μ (Real.sqrt 2) t k = airyGapLaw A k

/-- The gap input to Section 3.5, expressed through the actual Gibbs
block laws. The exterior control of Lemma 3.21 and the limiting
bridge estimates of Theorem 3.19 must supply this input. -/
def HasResampledAiryGapLimits (μ : Measure Ensemble) (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (t : ℝ) (k : ℕ), ∃ (a b : ℕ → ℝ) (m : ℕ → ℕ) (u : ℕ → Brownian.UnitTime)
      (E : ℕ → Set Ensemble) (_hab : ∀ n, a n < b n) (hk : ∀ n, k ≤ m n),
    (∀ n, physicalTime (a n) (b n) (u n) = t) ∧
    (∀ n, MeasurableSet[exteriorSigma 0 (m n) (a n) (b n)] (E n)) ∧
    Tendsto (fun n => μ (E n)) atTop (𝓝 1) ∧
    ∀ r : Fin k → ℝ, Tendsto (fun n => (μ (E n))⁻¹ * ∫⁻ L in E n,
      avoidanceBlockMeasure 1 (a n) (b n) 0 (m n) L
        (blockGapObservation (Real.sqrt 2) (u n) (hk n) ⁻¹' Ici r) ∂μ)
      atTop (𝓝 (airyGapLaw A k (Ici r)))

theorem airyGapMarginals_of_resampling {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    {A : ProbabilityMeasure Ensemble} (hG : HasBrownianGibbs 1 μ)
    (hResampling : HasResampledAiryGapLimits μ A) :
    HasAiryGapMarginals μ A := by
  intro t k
  obtain ⟨a,b,m,u,E,hab,hk,ht,hE,hProb,hLimit⟩ := hResampling t k
  exact gapObservationLaw_eq_of_resampled_tails hG hab hk ht hE hProb hLimit

/-- The Section 3.5 deduction of Theorem 2.9. Both remaining analytical
inputs occur as hypotheses, with Proposition 3.20 in the second implication. -/
theorem strongCharacterization_of_gapSteps (A : ProbabilityMeasure Ensemble)
    (hResampling : ∀ μ : ProbabilityMeasure Ensemble,
      HasBrownianGibbs 1 (μ : Measure Ensemble) → HasParabolicDecay (μ : Measure Ensemble) →
        HasResampledAiryGapLimits (μ : Measure Ensemble) A)
    (hIdentify : ∀ μ : ProbabilityMeasure Ensemble,
      HasBrownianGibbs 1 (μ : Measure Ensemble) → HasParabolicDecay (μ : Measure Ensemble) →
        HasAiryGapMarginals (μ : Measure Ensemble) A → HasIndependentAffineAiryShift (μ : Measure Ensemble)) :
    StrongCharacterization := by
  intro μ hG hD
  exact hIdentify μ hG hD (airyGapMarginals_of_resampling hG (hResampling μ hG hD))

end

end AggarwalHuang
