module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenTransport

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointJacobian
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Scalar hidden-coordinate transport after a Matsumoto–Yor shift -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped ENNReal Classical

namespace HalfSpaceKPZ.Polymer

/-- The exact Lebesgue Jacobian of the hidden initial-to-terminal change. -/
theorem lintegral_oyRankTwoHiddenTransport_jacobian (x A b : ℝ) (hA : 0 ≤ A)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in {v | 0 < 1-exp (v-x)*A},
      ENNReal.ofReal (1-exp (v-x)*A)⁻¹ * f (oyRankTwoHiddenTransport x A b v)) =
    ∫⁻ w, f w := by
  let C := exp b
  let D := exp (-x)*A
  let s := {v : ℝ | D*exp v < 1}
  let T := matsumotoYorMidpointStepInverse C D
  have hC : 0 < C := exp_pos _
  have hD : 0 ≤ D := mul_nonneg (exp_pos _).le hA
  have he (v : ℝ) : D*exp v = exp (v-x)*A := by
    unfold D
    rw [mul_right_comm,←exp_add]
    congr 2
    ring
  have hs' : {v : ℝ | 0 < 1-exp (v-x)*A} = s := by
    ext v
    change 0 < 1-exp (v-x)*A ↔ D*exp v < 1
    rw [he,sub_pos]
  have hs : MeasurableSet s := measurableSet_lt (measurable_const.mul measurable_exp) measurable_const
  have hImage : T '' s = univ :=
    eq_univ_of_forall fun w ↦ ⟨matsumotoYorMidpointStep C D w,
      matsumotoYorMidpointStep_range_condition hC hD w,matsumotoYorMidpointStep_leftInverse hC hD w⟩
  have hInj : InjOn T s := by
    intro v hv w hw h
    calc
      v = matsumotoYorMidpointStep C D (T v) := (matsumotoYorMidpointStep_rightInverse hC hv).symm
      _ = matsumotoYorMidpointStep C D (T w) := congrArg (matsumotoYorMidpointStep C D) h
      _ = w := matsumotoYorMidpointStep_rightInverse hC hw
  have hCV := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun v hv ↦ (hasDerivAt_matsumotoYorMidpointStepInverse (C := C) hv).hasDerivWithinAt) hInj f
  rw [hImage,Measure.restrict_univ] at hCV
  rw [hs']
  refine (setLIntegral_congr_fun hs fun v hv ↦ ?_).trans hCV.symm
  have h : 0 < 1-exp (v-x)*A := by rwa [←he,sub_pos]
  rw [he,abs_of_pos (inv_pos.mpr h),oyRankTwoHiddenTransport_eq_midpointInverse]

/-- The one-sided link transport keeps the original hidden coordinate
available through its inverse. This allows the second adjacent shift
to combine the unused left link with the original lower Toda action. -/
theorem lintegral_oyRankTwoHiddenTransport_right (x A b : ℝ) (hA : 0 ≤ A) (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ v in {v | 0 < 1-exp (v-x)*A},
      ENNReal.ofReal (exp (-exp (v-x))) *
        ENNReal.ofReal (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A)) *
        f v (oyRankTwoHiddenTransport x A b v)) =
      ∫⁻ w, ENNReal.ofReal (exp (-exp (w-(x-b)))) *
        f (matsumotoYorMidpointStep (exp b) (exp (-x)*A) w) w := by
  let C := exp b
  let D := exp (-x)*A
  let g (w : ℝ) := ENNReal.ofReal (exp (-exp (w-(x-b)))) * f (matsumotoYorMidpointStep C D w) w
  change _ = ∫⁻ w, g w
  rw [←lintegral_oyRankTwoHiddenTransport_jacobian x A b hA g]
  have hs : MeasurableSet {v : ℝ | 0 < 1-exp (v-x)*A} :=
    measurableSet_lt measurable_const (((measurable_id.sub_const _).exp.mul_const _).const_sub _)
  apply setLIntegral_congr_fun hs
  intro v hv
  change 0 < 1-exp (v-x)*A at hv
  have hd : D*exp v < 1 := by
    have h : D*exp v = exp (v-x)*A := by
      unfold D
      rw [mul_right_comm,←exp_add]
      congr 2
      ring
    rw [h]
    exact sub_pos.mp hv
  have hInv : matsumotoYorMidpointStep C D (oyRankTwoHiddenTransport x A b v) = v := by
    rw [oyRankTwoHiddenTransport_eq_midpointInverse]
    exact matsumotoYorMidpointStep_rightInverse (exp_pos _) hd
  have hRight : (exp (-exp (v-x))) *
        (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A)) =
      (1-exp (v-x)*A)⁻¹ * exp (-exp (oyRankTwoHiddenTransport x A b v-(x-b))) := by
    rw [oyRankTwoHiddenTransport_exp x A b v hv,←mul_div_assoc,←exp_add]
    rw [show -exp (v-x)+(exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A)) =
      -(exp (v-x)*exp (2*b)/(1-exp (v-x)*A)) by ring,div_eq_mul_inv,mul_comm]
  dsimp only
  rw [←ENNReal.ofReal_mul (exp_pos _).le,hRight,ENNReal.ofReal_mul (inv_nonneg.mpr hv.le)]
  unfold g
  rw [hInv,mul_assoc]

end HalfSpaceKPZ.Polymer
