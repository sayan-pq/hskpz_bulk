module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointGrid
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Gaussian change of variables on a midpoint interval -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- With the past fixed, the midpoint update is a monotone logarithmic
change of the next Gaussian coordinate. -/
@[expose] def matsumotoYorMidpointStep (C D x : ℝ) : ℝ :=
  x-log (C+D*exp x)

/-- The scalar inverse is defined on the positive logarithm domain. -/
@[expose] def matsumotoYorMidpointStepInverse (C D y : ℝ) : ℝ :=
  y+log C-log (1-D*exp y)

theorem matsumotoYorMidpointStep_range_condition {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (x : ℝ) :
    D * exp (matsumotoYorMidpointStep C D x) < 1 := by
  have hPos : 0 < C + D*exp x := add_pos_of_pos_of_nonneg hC (mul_nonneg hD (exp_pos _).le)
  rw [matsumotoYorMidpointStep,exp_sub,exp_log hPos,←mul_div_assoc]
  exact (div_lt_one hPos).mpr (lt_add_of_pos_left _ hC)

theorem matsumotoYorMidpointStep_leftInverse {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    Function.LeftInverse (matsumotoYorMidpointStepInverse C D) (matsumotoYorMidpointStep C D) := by
  intro x
  have hPos : 0 < C+D*exp x := add_pos_of_pos_of_nonneg hC (mul_nonneg hD (exp_pos _).le)
  have hEq : 1-D*exp (matsumotoYorMidpointStep C D x) = C/(C+D*exp x) := by
    rw [matsumotoYorMidpointStep,exp_sub,exp_log hPos]
    field_simp
    ring
  rw [matsumotoYorMidpointStepInverse,hEq,log_div hC.ne' hPos.ne',matsumotoYorMidpointStep]
  ring

theorem matsumotoYorMidpointStep_rightInverse {C D y : ℝ} (hC : 0 < C)
    (hy : D*exp y < 1) :
    matsumotoYorMidpointStep C D (matsumotoYorMidpointStepInverse C D y) = y := by
  have hPos : 0 < 1-D*exp y := sub_pos.mpr hy
  have hExp : exp (matsumotoYorMidpointStepInverse C D y) = exp y*C/(1-D*exp y) := by
    rw [matsumotoYorMidpointStepInverse,exp_sub,exp_add,exp_log hC,exp_log hPos]
  have hEq : C+D*exp (matsumotoYorMidpointStepInverse C D y) = C/(1-D*exp y) := by
    rw [hExp]
    field_simp
    ring
  rw [matsumotoYorMidpointStep,hEq,log_div hC.ne' hPos.ne',matsumotoYorMidpointStepInverse]
  ring

theorem hasDerivAt_matsumotoYorMidpointStepInverse {C D y : ℝ} (hy : D*exp y < 1) :
    HasDerivAt (matsumotoYorMidpointStepInverse C D) ((1-D*exp y)⁻¹) y := by
  have hPos : 0 < 1-D*exp y := sub_pos.mpr hy
  have hD := (((hasDerivAt_exp y).const_mul D).const_sub 1).log hPos.ne'
  change HasDerivAt (fun t ↦ log (1-D*exp t)) _ y at hD
  change HasDerivAt (fun t ↦ t+log C-log (1-D*exp t)) _ y
  convert (((hasDerivAt_id y).add_const (log C)).sub hD) using 1
  · rfl
  · change (1-D*exp y)⁻¹ = 1-(-(D*exp y)/(1-D*exp y))
    field_simp
    ring

end HalfSpaceKPZ.Polymer
