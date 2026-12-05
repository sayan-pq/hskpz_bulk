module

public import HalfSpaceKPZ.Polymer.BrownianPitmanOnePoint
public import HalfSpaceKPZ.Polymer.BrownianKarlinMcGregor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Rank-two Pitman kernel algebra

The old-maximum update and the new-maximum update cancel their common
heat kernel after integrating over a uniform hidden maximum. This gives
the scalar factor in the determinant transition in center-gap coordinates.
-/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The positive-gap Doob transform of the killed scalar Brownian kernel. -/
@[expose] def besselThreeTransitionDensity (T : ℝ≥0) (r s : ℝ) : ℝ :=
  s/r*(heatKernel T (s-r)-heatKernel T (s+r))

private theorem integral_pitman_new_maximum (T : ℝ≥0) (r s a : ℝ) :
    (∫ m in 0..a, 2*(s+r-2*m)/(T:ℝ)*heatKernel T (s+r-2*m)) =
      heatKernel T (s+r-2*a)-heatKernel T (s+r) := by
  have hD (m : ℝ) : HasDerivAt (fun v ↦ heatKernel T (s+r-2*v))
      (2*(s+r-2*m)/(T:ℝ)*heatKernel T (s+r-2*m)) m := by
    convert (hasDerivAt_heatKernel T (s+r-2*m)).comp m
      ((hasDerivAt_const m (s+r)).sub ((hasDerivAt_id m).const_mul 2)) using 1
    · funext v
      rfl
    · ring
  have hC : Continuous (fun m ↦ 2*(s+r-2*m)/(T:ℝ)*heatKernel T (s+r-2*m)) := by
    have h : Continuous (fun m : ℝ ↦ s+r-2*m) :=
      continuous_const.sub (continuous_id.const_mul 2)
    exact ((h.const_mul 2).div_const _).mul ((continuous_heatKernel T).comp h)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun m _ ↦ hD m)
    (hC.intervalIntegrable (μ := volume) 0 a)
  simpa only [mul_zero,sub_zero] using h

/-- The exact cancellation for a hidden starting maximum uniform on `[0,r]`.
The first term corresponds to the old maximum staying fixed. In the
second term the Brownian path attains a new maximum. -/
theorem pitman_hiddenMaximum_intertwining (T : ℝ≥0) (r s m' : ℝ) :
    (if m' ≤ r then heatKernel T (s-r)-heatKernel T (s+r-2*m') else 0) +
      (∫ m in 0..min r m', 2*(s+r-2*m)/(T:ℝ)*heatKernel T (s+r-2*m)) =
      heatKernel T (s-r)-heatKernel T (s+r) := by
  rw [integral_pitman_new_maximum]
  by_cases hm : m' ≤ r
  · rw [ite_eq_left hm,min_eq_right hm]
    ring
  · rw [ite_eq_right hm,min_eq_left (le_of_not_ge hm),zero_add]
    congr 2
    ring

/-- A two-line ordered configuration in orthonormal center-gap coordinates. -/
@[expose] def brownianCenterGapConfig (u r : ℝ) : Fin 2 → ℝ :=
  ![(u-r)/√2,(u+r)/√2]

end HalfSpaceKPZ.Polymer
