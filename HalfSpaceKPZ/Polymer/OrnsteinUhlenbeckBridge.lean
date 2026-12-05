module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckKernel
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity

import Mathlib.Topology.Order.IntermediateValue

/-! # Scalar OU bridges from Brownian bridges by a deterministic time change -/

noncomputable section

public section

open MeasureTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Brownian time corresponding to elapsed OU time in the unit-variance convention. -/
@[expose] def ouBrownianClockReal (t : ℝ) : ℝ := exp (2*t)-1

/-- The OU clock on nonnegative times. -/
@[expose] def ouBrownianClock (t : ℝ≥0) : ℝ≥0 := (ouBrownianClockReal t).toNNReal

theorem ouBrownianClockReal_strictMono : StrictMono ouBrownianClockReal := by
  intro s t h
  exact sub_lt_sub_right (exp_lt_exp.mpr (by linarith)) 1

theorem coe_ouBrownianClock (t : ℝ≥0) : (ouBrownianClock t : ℝ) = ouBrownianClockReal t := by
  apply Real.coe_toNNReal
  unfold ouBrownianClockReal
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

@[simp] theorem ouBrownianClock_zero : ouBrownianClock 0 = 0 := by
  apply NNReal.eq
  rw [coe_ouBrownianClock]
  simp [ouBrownianClockReal]

theorem ouBrownianClock_strictMono : StrictMono ouBrownianClock := by
  intro s t h
  exact (NNReal.coe_lt_coe).mp (by
    rw [coe_ouBrownianClock,coe_ouBrownianClock]
    exact ouBrownianClockReal_strictMono h)

theorem continuous_ouBrownianClock : Continuous ouBrownianClock := by
  unfold ouBrownianClock ouBrownianClockReal
  fun_prop

/-- Variance-one stationary OU transition at elapsed time `t`. -/
@[expose] def ouElapsedKernel (t x y : ℝ) : ℝ := ornsteinUhlenbeckKernel (exp (-t)) x y

private theorem heatKernel_positive_scale (v : ℝ) (hv : 0 ≤ v) (c z : ℝ) (hc : 0 < c) :
    heatKernel ((c^2*v).toNNReal) (c*z) = c⁻¹*heatKernel v.toNNReal z := by
  have hcv : 0 ≤ c^2*v := mul_nonneg (sq_nonneg _) hv
  simp only [heatKernel_apply,Real.coe_toNNReal _ hcv,Real.coe_toNNReal _ hv]
  have hExp : -(c*z)^2/(2*(c^2*v)) = -z^2/(2*v) := by
    rw [show -(c*z)^2 = c^2*(-z^2) by ring,
      show 2*(c^2*v) = c^2*(2*v) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]
  rw [hExp,show 2*π*(c^2*v) = c^2*(2*π*v) by ring,
    sqrt_mul (sq_nonneg c),sqrt_sq hc.le,mul_inv]
  ring

/-- The change of Brownian time and space gives the OU transition density
with one inverse-space Jacobian at the arrival time. -/
theorem fullChainKernel_ouBrownianClockReal {s t : ℝ} (hst : s < t) (x y : ℝ) :
    fullChainKernel (ouBrownianClockReal t-ouBrownianClockReal s) (exp s*x) (exp t*y) =
      (exp t)⁻¹ * ouElapsedKernel (t-s) x y := by
  let r := exp (-(t-s))
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr' : 0 ≤ 1+r := add_nonneg zero_le_one (exp_pos _).le
  have hvar : 0 ≤ 1-r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le) hr']
  have hscale : exp t*r = exp s := by
    unfold r
    rw [← exp_add]
    congr 1
    ring
  have hclock : ouBrownianClockReal t-ouBrownianClockReal s = (exp t)^2*(1-r^2) := by
    have hSq (w : ℝ) : exp (2*w) = (exp w)^2 := by rw [pow_two,← exp_add]; congr 1; ring
    simp only [ouBrownianClockReal,hSq]
    rw [← hscale,mul_pow]
    ring
  have hx : exp t*y-exp s*x = exp t*(y-r*x) := by rw [← hscale]; ring
  unfold fullChainKernel ouElapsedKernel ornsteinUhlenbeckKernel
  rw [hclock,hx]
  exact heatKernel_positive_scale _ hvar (exp t) (y-r*x) (exp_pos t)

/-- Evaluating an ordinary OU bridge amounts to evaluating the Brownian
bridge from `x` to `e^T y` at clock time `e^{2t}-1` and multiplying by `e^{-t}`. -/
@[expose] def ornsteinUhlenbeckBridgePath (T : ℝ≥0) (x y : ℝ)
    (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) where
  toFun t := exp (-(t:ℝ))*brownianBridgePath (ouBrownianClock T) x (exp (T:ℝ)*y) p (ouBrownianClock t)
  continuous_toFun := (continuous_exp.comp NNReal.continuous_coe.neg).mul
    ((brownianBridgePath _ _ _ p).continuous.comp continuous_ouBrownianClock)

theorem measurable_ornsteinUhlenbeckBridgePath (T : ℝ≥0) (x y : ℝ) :
    Measurable (ornsteinUhlenbeckBridgePath T x y) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((ContinuousMap.measurable_eval (ouBrownianClock t)).comp
      (measurable_brownianBridgePath _ _ _)).const_mul _

/-- The transformed bridge starts at its prescribed first endpoint. -/
theorem ornsteinUhlenbeckBridgePath_eval_zero_ae (T : ℝ≥0) (x y : ℝ) :
    ∀ᵐ p ∂brownianPathLaw, ornsteinUhlenbeckBridgePath T x y p 0 = x := by
  filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with p hp
  simpa [ornsteinUhlenbeckBridgePath,brownianBridgePath,bridge,centeredBridge] using hp

/-- The transformed bridge hits its prescribed terminal endpoint. -/
theorem ornsteinUhlenbeckBridgePath_eval_end {T : ℝ≥0} (hT : 0 < T) (x y : ℝ)
    (p : C(ℝ≥0,ℝ)) : ornsteinUhlenbeckBridgePath T x y p T = y := by
  have hU : 0 < ouBrownianClock T := by
    have h := ouBrownianClock_strictMono hT
    simpa only [ouBrownianClock_zero] using h
  have hU' : (ouBrownianClock T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hU.ne'
  simp only [ornsteinUhlenbeckBridgePath,brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,
    div_self hU',one_mul,sub_self,zero_add,add_sub_cancel]
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

end HalfSpaceKPZ.Polymer
