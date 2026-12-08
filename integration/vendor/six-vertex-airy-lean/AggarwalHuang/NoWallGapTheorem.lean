import AggarwalHuang.SmallSupportDysonGapTheorem
import AggarwalHuang.NoWallGapEstimates
import AggarwalHuang.RecenteringGapEstimates

/-!
# Unconditional no-wall gap estimates from the proved small-source Dyson theorem
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

noncomputable section

theorem hasLongBridgeFixedTimeGapBounds : HasLongBridgeFixedTimeGapBounds :=
  hasLongBridgeFixedTimeGapBounds_of_smallSupportDyson hasSmallSupportDysonGapBounds

theorem hasSharpenedNoWallGapEstimates : HasSharpenedNoWallGapEstimates :=
  hasSharpenedNoWallGapEstimates_of_smallSupportDyson hasSmallSupportDysonGapBounds

theorem hasGapEstimates_of_brownianGibbs {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) : HasGapEstimates μ :=
  hasGapEstimates_of_noWall hG hasLowerWallGapCoupling hasSharpenedNoWallGapEstimates

end
end AggarwalHuang
