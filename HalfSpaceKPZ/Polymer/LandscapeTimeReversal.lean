module

public import HalfSpaceKPZ.Polymer.LandscapeSpatialModulus

/-! # Time reversal on the landscape scaling -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Reflection of physical time exchanges the two endpoints of the
landscape-scaled height on a common probability-one event. -/
theorem ae_landscapeSHEHeight_reverseTime
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (e : SHEEndpointDomain univ),
      landscapeSHEHeight Z hT (reverseSHEEndpointTime e)
        (reindexWhiteNoise measurePreserving_reflectTime ω) = landscapeSHEHeight Z hT e ω := by
  filter_upwards [Z.ae_reverseTime fullChainKernel_symm] with ω hω T hT e
  have hA : bulkRescaledEndpoints hT 0 (reverseSHEEndpointTime e) =
      reverseSHEEndpointTime (bulkRescaledEndpoints hT 0 e) := by
    apply Subtype.ext
    simp [bulkRescaledEndpoints,reverseSHEEndpointTime,reflectTime,mul_neg]
  unfold landscapeSHEHeight
  rw [hA,hω]
  have he : (reverseSHEEndpointTime e).val.2.2-(reverseSHEEndpointTime e).val.1.2 =
      e.val.2.2-e.val.1.2 := by simp [reverseSHEEndpointTime,reflectTime,sub_eq_add_neg,add_comm]
  rw [he]

end HalfSpaceKPZ.Polymer
