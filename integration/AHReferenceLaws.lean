import HalfSpaceKPZ.Probability.AHUnitBridge
import HalfSpaceKPZ.Polymer.AiryExtendedHeatKernel
import SixVertexJams.AiryKernel

/-! # Reference-law identities for the six-vertex AHCHAR integration -/

noncomputable section

open MeasureTheory Set

namespace HalfSpaceKPZ

theorem ahBrownianUnitLaw_eq_sixVertex :
    ahBrownianUnitLaw = SixVertexJams.Brownian.brownianUnitMeasure := by
  apply ahUnitPathLaw_eq_of_linearCombinations
  intro s a
  rw [ahBrownianUnitLaw_linearCombination_gaussian Subtype.val a,
    SixVertexJams.Brownian.brownianUnitMeasure_linearCombination_gaussian Subtype.val a]

theorem ahBrownianUnitBridgeLaw_eq_sixVertex :
    ahBrownianUnitBridgeLaw = SixVertexJams.Brownian.brownianUnitBridgeMeasure := by
  rw [ahBrownianUnitBridgeLaw,ahBrownianUnitLaw_eq_sixVertex,
    SixVertexJams.Brownian.brownianUnitBridgeMeasure]
  congr 1
  funext f
  ext t
  exact (SixVertexJams.Brownian.bridgeFromBrownian_apply f t).symm

namespace Polymer

theorem airyAi_eq_sixVertex (x : ℝ) : airyAi x = SixVertexJams.Airy.ai x := by
  have hI : airyVerticalIntegral 1 x = ∫ v : ℝ, SixVertexJams.Airy.airyVertical x 1 v := by
    unfold airyVerticalIntegral
    apply integral_congr_ae
    filter_upwards with v
    unfold SixVertexJams.Airy.airyVertical SixVertexJams.Airy.airyEntire
    apply congrArg Complex.exp
    push_cast
    ring
  rw [airyAi_eq_real_vertical,hI,SixVertexJams.Airy.ai]

theorem extendedAiryKernel_eq_sixVertex (s x t y : ℝ) :
    extendedAiryKernel s x t y = SixVertexJams.Airy.extendedKernel s x t y := by
  unfold extendedAiryKernel SixVertexJams.Airy.extendedKernel
  simp only [airyAi_eq_sixVertex,mul_comm (t-s)]
  rw [integral_Iic_eq_integral_Iio]

end Polymer
end HalfSpaceKPZ
