module

public import HalfSpaceKPZ.Polymer.HermiteTopBlockActualGibbs
public import HalfSpaceKPZ.Polymer.AiryConsecutiveBlockGibbs
public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicContinuity

/-! # Brownian Gibbs resampling and finite geodesics of the Airy ensemble -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Every consecutive rank block has the variance-two Brownian bridge
resampling law between its two nearest surviving curves, given the full exterior. -/
theorem parabolicAiryConsecutiveBlockNearestBrownianGibbs (u m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    parabolicAiryRankedPathLaw.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
      airyConsecutiveBlockWindow u m a T f)) =
      (parabolicAiryRankedPathLaw.map (airyConsecutiveBlockExterior u m a T)).compProd
        (airyConsecutiveBlockNearestBridgeKernel u m a hT) :=
  parabolicAiryConsecutiveBlockNearestBrownianGibbs_of_top parabolicAiryTopBlockBrownianGibbs u m a T hT

/-- All finite canonical rational Airy last-passage queries have unique
maximizing jump clocks on one event of probability one. -/
theorem ae_parabolicAiryLastPassage_rationalSources_unique : ∀ᵐ f ∂parabolicAiryRankedPathLaw,
    ∀ (k : ℕ) (x : {q : ℚ // 0 < q}) (y : ℚ),
      airySheetLastPassageStart x.val k ≤ (y:ℝ) →
      HasUniqueLastPassageGeodesic f 0 k (airySheetLastPassageStart x.val k) y :=
  ae_parabolicAiryLastPassage_rationalSources_unique_of_topBlockGibbs parabolicAiryTopBlockBrownianGibbs

end HalfSpaceKPZ.Polymer
