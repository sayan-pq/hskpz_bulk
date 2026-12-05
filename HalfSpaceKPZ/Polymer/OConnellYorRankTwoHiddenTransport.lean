module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointJacobian
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Scalar hidden-coordinate transport after a Matsumoto–Yor shift -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped ENNReal Classical

namespace HalfSpaceKPZ.Polymer

/-- The inverse change in the hidden coordinate at a fixed transformed
driver with exponential mass `A` and terminal value `b`. -/
@[expose] def oyRankTwoHiddenTransport (x A b v : ℝ) : ℝ :=
  v+b-log (1-exp (v-x)*A)

theorem oyRankTwoHiddenTransport_eq_midpointInverse (x A b v : ℝ) :
    oyRankTwoHiddenTransport x A b v = matsumotoYorMidpointStepInverse (exp b) (exp (-x)*A) v := by
  rw [oyRankTwoHiddenTransport,matsumotoYorMidpointStepInverse,log_exp,exp_sub,exp_neg,div_eq_mul_inv]
  ring_nf

theorem oyRankTwoHiddenTransport_exp (x A b v : ℝ) (h : 0 < 1-exp (v-x)*A) :
    exp (oyRankTwoHiddenTransport x A b v-(x-b)) = exp (v-x)*exp (2*b)/(1-exp (v-x)*A) := by
  rw [oyRankTwoHiddenTransport]
  rw [show v+b-log (1-exp (v-x)*A)-(x-b) = ((v-x)+2*b)-log (1-exp (v-x)*A) by ring]
  rw [exp_sub,exp_add,exp_log h]

private theorem oyRankTwoHiddenTransport_exp_neg (x A b v : ℝ) (h : 0 < 1-exp (v-x)*A) :
    exp (-oyRankTwoHiddenTransport x A b v-(x-b)) = exp (-v-x)-exp (-2*x)*A := by
  rw [oyRankTwoHiddenTransport]
  rw [show -(v+b-log (1-exp (v-x)*A))-(x-b) = (-v-x)+log (1-exp (v-x)*A) by ring]
  rw [exp_add,exp_log h,mul_sub,mul_one,←mul_assoc,←exp_add]
  congr 3
  ring

/-- The terminal likelihood times the initial link is the final link
times the Toda Feynman–Kac weight and the exact hidden Jacobian. -/
theorem oyRankTwoHiddenTransport_weight (x A b v : ℝ) (h : 0 < 1-exp (v-x)*A) :
    oyRankTwoHiddenWeight x v *
      (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A)) =
      (1-exp (v-x)*A)⁻¹ *
        (exp (-(exp (-2*x)*A))*oyRankTwoHiddenWeight (x-b) (oyRankTwoHiddenTransport x A b v)) := by
  unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
  rw [oyRankTwoHiddenTransport_exp x A b v h,oyRankTwoHiddenTransport_exp_neg x A b v h,
    ←mul_div_assoc,←exp_add,←exp_add,div_eq_mul_inv]
  rw [mul_comm]
  congr 2
  rw [←exp_add]
  congr 1
  ring

/-- Integrate out the initial hidden coordinate while retaining the
terminal hidden coordinate in the test. -/
theorem lintegral_oyRankTwoHiddenTransport (x A b : ℝ) (hA : 0 ≤ A) (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in {v | 0 < 1-exp (v-x)*A},
      ENNReal.ofReal (oyRankTwoHiddenWeight x v) *
        ENNReal.ofReal (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A)) *
        f (oyRankTwoHiddenTransport x A b v)) =
    ∫⁻ w, ENNReal.ofReal (exp (-(exp (-2*x)*A))) *
      ENNReal.ofReal (oyRankTwoHiddenWeight (x-b) w)*f w := by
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
  let g (w : ℝ) := ENNReal.ofReal (exp (-(exp (-2*x)*A))) *
    ENNReal.ofReal (oyRankTwoHiddenWeight (x-b) w)*f w
  have hCV := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun v hv ↦ (hasDerivAt_matsumotoYorMidpointStepInverse (C := C) hv).hasDerivWithinAt)
    hInj g
  rw [hImage,Measure.restrict_univ] at hCV
  rw [hs']
  refine (setLIntegral_congr_fun hs fun v hv ↦ ?_).trans hCV.symm
  have h : 0 < 1-exp (v-x)*A := by rwa [←he,sub_pos]
  have hw : matsumotoYorMidpointStepInverse C D v = oyRankTwoHiddenTransport x A b v :=
    (oyRankTwoHiddenTransport_eq_midpointInverse x A b v).symm
  rw [←ENNReal.ofReal_mul (by unfold oyRankTwoHiddenWeight; positivity),
    oyRankTwoHiddenTransport_weight x A b v h,he,abs_of_pos (inv_pos.mpr h)]
  unfold g
  rw [hw]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr h.le),ENNReal.ofReal_mul (exp_pos _).le,mul_assoc]

end HalfSpaceKPZ.Polymer
