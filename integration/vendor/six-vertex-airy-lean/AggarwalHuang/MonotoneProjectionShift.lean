import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # A uniformly monotone projection controls distance from a translated parameter -/

namespace AggarwalHuang
open Set
noncomputable section

theorem exists_shift_le_four_abs_of_deriv_quarter {R : ℝ} (hR : 0 ≤ R)
    (X : ℝ → ℝ) (hDiff : ∀ q ∈ Icc (-R) R, DifferentiableAt ℝ X q)
    (hSlope : ∀ q ∈ Icc (-R) R,(1/4:ℝ) ≤ deriv X q) :
    ∃ β ∈ Icc (-R) R, ∀ q ∈ Icc (-R) R, |q-β| ≤ 4*|X q| := by
  have hCont : ContinuousOn X (Icc (-R) R) := fun q hq => (hDiff q hq).continuousAt.continuousWithinAt
  have hLower (a : ℝ) (ha : a ∈ Icc (-R) R) (b : ℝ) (hb : b ∈ Icc (-R) R) (hab : a ≤ b) :
      (1/4:ℝ)*(b-a) ≤ X b-X a :=
    (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv hCont
      (fun q hq => (hDiff q (interior_subset hq)).differentiableWithinAt)
      (fun q hq => hSlope q (interior_subset hq)) a ha b hb hab
  have hLeft : -R ∈ Icc (-R) R := left_mem_Icc.mpr (neg_le_self hR)
  have hRight : R ∈ Icc (-R) R := right_mem_Icc.mpr (neg_le_self hR)
  by_cases hL : 0 ≤ X (-R)
  · refine ⟨-R,hLeft,fun q hq => ?_⟩
    have h := hLower (-R) hLeft q hq hq.1
    rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]
    linarith only [h,hL,le_abs_self (X q)]
  by_cases hU : X R ≤ 0
  · refine ⟨R,hRight,fun q hq => ?_⟩
    have h := hLower q hq R hRight hq.2
    rw [abs_of_nonpos (sub_nonpos.mpr hq.2)]
    linarith only [h,hU,neg_le_abs (X q)]
  obtain ⟨β,hβ,hZero⟩ := intermediate_value_Icc (neg_le_self hR) hCont
    (show (0:ℝ) ∈ Icc (X (-R)) (X R) from ⟨(lt_of_not_ge hL).le,(lt_of_not_ge hU).le⟩)
  refine ⟨β,hβ,fun q hq => ?_⟩
  by_cases hβq : β ≤ q
  · have h := hLower β hβ q hq hβq
    rw [hZero] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hβq)]
    linarith only [h,le_abs_self (X q)]
  · have hqβ := le_of_not_ge hβq
    have h := hLower q hq β hβ hqβ
    rw [hZero] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hqβ)]
    linarith only [h,neg_le_abs (X q)]

theorem single_cut_coordinates_sqrt_le_twentyfive {p q β X D : ℝ} (hD : 0 ≤ D)
    (hp : |p| ≤ 4*D) (hX : |X| ≤ 6*D) (hShift : |q-β| ≤ 4*|X|) :
    Real.sqrt (p^2+(q-β)^2) ≤ 25*D := by
  have hq : |q-β| ≤ 24*D := by linarith only [hX,hShift]
  have hpSq := mul_self_le_mul_self (abs_nonneg p) hp
  have hqSq := mul_self_le_mul_self (abs_nonneg (q-β)) hq
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith only [hpSq,hqSq,sq_nonneg D,sq_abs p,sq_abs (q-β)]⟩

end
end AggarwalHuang
