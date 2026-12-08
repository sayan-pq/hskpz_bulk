import AggarwalHuang.NoWallGapTheorem
import AggarwalHuang.CoarseHolderFromBridge
import AggarwalHuang.MediumScaleGibbs
import AggarwalHuang.RecenteringOnScaleEstimates

/-!
# The complete on-scale estimate for a Brownian Gibbs ensemble
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

noncomputable section

theorem hasOnScaleEstimates_of_brownianGibbs {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) : HasOnScaleEstimates μ :=
  hasOnScaleEstimates_of_parts (hasMediumScaleEstimates_of_gibbs hG)
    (hasRegularEstimates_of_brownianGibbs hG) (hasGapEstimates_of_brownianGibbs hG)

end
end AggarwalHuang
