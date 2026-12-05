module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Probability.DyadicEighthHolder

/-! # Local Hölder bounds for the stationary Airy ranked paths -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A fixed rank almost surely satisfies a Hölder bound of exponent `17/48`
on each prescribed unit interval. -/
theorem ae_airyRankedContinuousPathLaw_holder_unitInterval (rank : ℕ) (a : ℝ) :
    ∀ᵐ f ∂airyRankedContinuousPathLaw, ∃ K : ℝ, 0 ≤ K ∧
      ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1), |f rank s-f rank t| ≤ K*|s-t|^(17/48:ℝ) := by
  have hCont : ∀ᵐ f ∂airyRankedContinuousPathLaw, Continuous (fun t ↦ f rank t) :=
    ae_of_all _ fun f ↦ (f rank).continuous
  have hC : 0 ≤ (549755814016:ℝ)*ouLocalAbsMomentConstant 4 :=
    mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  exact ae_holderOn_unitInterval_of_eighthMoment
    (P := airyRankedContinuousPathLaw) (X := fun t f ↦ f rank t) hCont a hC
    (fun s _ t _ ↦ airyRankedContinuousPathLaw_eighthMoment rank s t)

end HalfSpaceKPZ.Polymer
