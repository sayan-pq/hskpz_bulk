module

public import HalfSpaceKPZ.Heat.DerivativeBounds
public import HalfSpaceKPZ.Heat.RobinBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian spatial increment bounds at and away from the wall -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

private theorem heatKernel_image_le (t x y : ℝ≥0) :
    heatKernel t ((y : ℝ) + x) ≤ heatKernel t ((y : ℝ) - x) := by
  have h := neumannHeatKernel_le_two_mul_full t x y
  rw [neumannHeatKernel, two_mul] at h
  exact le_of_add_le_add_left h

private theorem image_increments_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y z : ℝ≥0) :
    |heatKernel t ((z : ℝ) - x) - heatKernel t ((y : ℝ) - x)| +
      |heatKernel t ((z : ℝ) + x) - heatKernel t ((y : ℝ) + x)| ≤
      (2 * (2 * Real.exp 1)) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ *
        (heatKernel (4 * t) ((y : ℝ) - x) + heatKernel (4 * t) ((z : ℝ) - x)) := by
  let C := (2 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h₁ := abs_heatKernel_sub_le ht hθ hθ₁ ((y : ℝ) - x) ((z : ℝ) - x)
  have h₂ := abs_heatKernel_sub_le ht hθ hθ₁ ((y : ℝ) + x) ((z : ℝ) + x)
  rw [sub_sub_sub_cancel_right] at h₁
  rw [add_sub_add_right_eq_sub] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add (heatKernel_image_le (4 * t) x y) (heatKernel_image_le (4 * t) x z)) hC)
  have h := add_le_add h₁ h₂'
  refine h.trans_eq ?_
  ring

/-- The killed heat-kernel increment is bounded up to the absorbing wall. -/
theorem abs_dirichletHeatKernel_sub_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y z : ℝ≥0) :
    |dirichletHeatKernel t x z - dirichletHeatKernel t x y| ≤
      (4 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ *
        (heatKernel (4 * t) ((y : ℝ) - x) + heatKernel (4 * t) ((z : ℝ) - x)) := by
  rw [dirichletHeatKernel, dirichletHeatKernel, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    (image_increments_le ht hθ hθ₁ x y z))

/-- The reflected heat-kernel increment is bounded up to the reflecting wall. -/
theorem abs_neumannHeatKernel_sub_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y z : ℝ≥0) :
    |neumannHeatKernel t x z - neumannHeatKernel t x y| ≤
      (4 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ *
        (heatKernel (4 * t) ((y : ℝ) - x) + heatKernel (4 * t) ((z : ℝ) - x)) := by
  rw [neumannHeatKernel, neumannHeatKernel, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    (image_increments_le ht hθ hθ₁ x y z))

private theorem abs_robinCorrection_sub_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a : ℝ) (x y z : ℝ≥0) :
    |(∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (x + (z : ℝ) + w)) -
        ∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (x + (y : ℝ) + w)| ≤
      ((2 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ) *
        ((Real.exp (a ^ 2 * ((4 * t : ℝ≥0) : ℝ)) * √(Real.pi * ((4 * t : ℝ≥0) : ℝ))) *
          (heatKernel (4 * t) ((y : ℝ) - x) + heatKernel (4 * t) ((z : ℝ) - x))) := by
  let C := (2 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ
  let f (u : ℝ≥0) (v : ℝ≥0) (w : ℝ) := Real.exp (-a * w) * heatKernel u (x + (v : ℝ) + w)
  let T := 4 * t
  have hT : T ≠ 0 := by dsimp only [T]; positivity
  have hInt (u : ℝ≥0) (hu : u ≠ 0) (v : ℝ≥0) : IntegrableOn (f u v) (Ioi (0 : ℝ)) :=
    (integrable_robin_correction hu a ((x : ℝ) + v)).integrableOn
  change |(∫ w in Ioi (0 : ℝ), f t z w) - ∫ w in Ioi (0 : ℝ), f t y w| ≤ _
  rw [← integral_sub (hInt t ht.ne' z) (hInt t ht.ne' y)]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h := norm_integral_le_of_norm_le (((hInt T hT y).add (hInt T hT z)).const_mul C)
    (ae_of_all _ fun w ↦ show ‖f t z w - f t y w‖ ≤ C * (f T y w + f T z w) by
      dsimp only [f]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← mul_add, mul_left_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have h := abs_heatKernel_sub_le ht hθ hθ₁ ((x : ℝ) + y + w) ((x : ℝ) + z + w)
      rwa [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] at h)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  change _ ≤ C * ∫ w in Ioi (0 : ℝ), f T y w + f T z w at h
  rw [integral_add (hInt T hT y) (hInt T hT z)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [mul_add]
  exact add_le_add (robin_correction_le hT a x y) (robin_correction_le hT a x z)

/-- The Robin heat-kernel increment has the same spatial Hölder exponents as
the full-space heat kernel, with the correction bounded at the enlarged variance. -/
theorem abs_robinHeatKernel_sub_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (α : ℝ) (x y z : ℝ≥0) :
    |robinHeatKernel α t x z - robinHeatKernel α t x y| ≤
      (2 + 2 * |α - 1 / 2| * (Real.exp ((α - 1 / 2) ^ 2 * ((4 * t : ℝ≥0) : ℝ)) *
        √(Real.pi * ((4 * t : ℝ≥0) : ℝ)))) *
        ((2 * Real.exp 1) * (|(z : ℝ) - y| / √(t : ℝ)) ^ θ) *
        (heatKernel (4 * t) ((y : ℝ) - x) + heatKernel (4 * t) ((z : ℝ) - x)) := by
  rw [robinHeatKernel, robinHeatKernel, sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (add_le_add (abs_neumannHeatKernel_sub_le ht hθ hθ₁ x y z)
    (mul_le_mul_of_nonneg_left (abs_robinCorrection_sub_le ht hθ hθ₁ (α - 1 / 2) x y z)
      (mul_nonneg (by norm_num) (abs_nonneg _)))).trans_eq ?_
  ring

private theorem image_timeIncrements_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y : ℝ≥0) :
    |heatKernel t ((y : ℝ) - x) - heatKernel s ((y : ℝ) - x)| +
      |heatKernel t ((y : ℝ) + x) - heatKernel s ((y : ℝ) + x)| ≤
      12 * (((t : ℝ) - s) / (s : ℝ)) ^ θ *
        (heatKernel (4 * s) ((y : ℝ) - x) + heatKernel (4 * t) ((y : ℝ) - x)) := by
  let C := 6 * (((t : ℝ) - s) / (s : ℝ)) ^ θ
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h₁ := abs_heatKernel_time_sub_le hs hst hθ hθ₁ ((y : ℝ) - x)
  have h₂ := (abs_heatKernel_time_sub_le hs hst hθ hθ₁ ((y : ℝ) + x)).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (heatKernel_image_le (4 * s) x y) (heatKernel_image_le (4 * t) x y)) hC)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The killed heat kernel has Gaussian temporal increments up to the wall. -/
theorem abs_dirichletHeatKernel_time_sub_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y : ℝ≥0) :
    |dirichletHeatKernel t x y - dirichletHeatKernel s x y| ≤
      12 * (((t : ℝ) - s) / (s : ℝ)) ^ θ *
        (heatKernel (4 * s) ((y : ℝ) - x) + heatKernel (4 * t) ((y : ℝ) - x)) := by
  rw [dirichletHeatKernel, dirichletHeatKernel, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (image_timeIncrements_le hs hst hθ hθ₁ x y)

/-- The reflecting heat kernel has Gaussian temporal increments up to the wall. -/
theorem abs_neumannHeatKernel_time_sub_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x y : ℝ≥0) :
    |neumannHeatKernel t x y - neumannHeatKernel s x y| ≤
      12 * (((t : ℝ) - s) / (s : ℝ)) ^ θ *
        (heatKernel (4 * s) ((y : ℝ) - x) + heatKernel (4 * t) ((y : ℝ) - x)) := by
  rw [neumannHeatKernel, neumannHeatKernel, add_sub_add_comm]
  exact (abs_add_le _ _).trans (image_timeIncrements_le hs hst hθ hθ₁ x y)

private theorem abs_robinCorrection_time_sub_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a : ℝ) (x y : ℝ≥0) :
    |(∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (x + (y : ℝ) + w)) -
        ∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel s (x + (y : ℝ) + w)| ≤
      (6 * (((t : ℝ) - s) / (s : ℝ)) ^ θ) *
        (Real.exp (a ^ 2 * ((4 * t : ℝ≥0) : ℝ)) * √(Real.pi * ((4 * t : ℝ≥0) : ℝ)) *
          (heatKernel (4 * s) ((y : ℝ) - x) + heatKernel (4 * t) ((y : ℝ) - x))) := by
  let C := 6 * (((t : ℝ) - s) / (s : ℝ)) ^ θ
  let f (u : ℝ≥0) (w : ℝ) := Real.exp (-a * w) * heatKernel u (x + (y : ℝ) + w)
  have ht := hs.trans_le hst
  have hs₄ : (4 * s : ℝ≥0) ≠ 0 := by positivity
  have ht₄ : (4 * t : ℝ≥0) ≠ 0 := by positivity
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hInt (u : ℝ≥0) (hu : u ≠ 0) : IntegrableOn (f u) (Ioi (0 : ℝ)) :=
    (integrable_robin_correction hu a ((x : ℝ) + y)).integrableOn
  change |(∫ w in Ioi (0 : ℝ), f t w) - ∫ w in Ioi (0 : ℝ), f s w| ≤ _
  rw [← integral_sub (hInt t ht.ne') (hInt s hs.ne')]
  have h := norm_integral_le_of_norm_le (((hInt (4*s) hs₄).add (hInt (4*t) ht₄)).const_mul C)
    (ae_of_all _ fun w ↦ show ‖f t w - f s w‖ ≤ C * (f (4*s) w + f (4*t) w) by
      dsimp only [f]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← mul_add, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (abs_heatKernel_time_sub_le hs hst hθ hθ₁ _) (Real.exp_nonneg _))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  change _ ≤ C * ∫ w in Ioi (0 : ℝ), f (4*s) w + f (4*t) w at h
  rw [integral_add (hInt (4*s) hs₄) (hInt (4*t) ht₄)] at h
  have hst₄ : ((4 * s : ℝ≥0) : ℝ) ≤ ((4 * t : ℝ≥0) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hst' (by norm_num)
  have hFactor : Real.exp (a ^ 2 * ((4 * s : ℝ≥0) : ℝ)) * √(Real.pi * ((4 * s : ℝ≥0) : ℝ)) ≤
      Real.exp (a ^ 2 * ((4 * t : ℝ≥0) : ℝ)) * √(Real.pi * ((4 * t : ℝ≥0) : ℝ)) :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst₄ (sq_nonneg _)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst₄ Real.pi_pos.le)) (Real.sqrt_nonneg _)
      (Real.exp_nonneg _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [mul_add]
  exact add_le_add ((robin_correction_le hs₄ a x y).trans
    (mul_le_mul_of_nonneg_right hFactor (heatKernel_nonneg _ _))) (robin_correction_le ht₄ a x y)

/-- The Robin heat kernel has Gaussian temporal increments up to the wall,
with the correction controlled at the larger variance. -/
theorem abs_robinHeatKernel_time_sub_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (α : ℝ) (x y : ℝ≥0) :
    |robinHeatKernel α t x y - robinHeatKernel α s x y| ≤
      (2 + 2 * |α - 1 / 2| * (Real.exp ((α - 1 / 2) ^ 2 * ((4 * t : ℝ≥0) : ℝ)) *
        √(Real.pi * ((4 * t : ℝ≥0) : ℝ)))) *
        (6 * (((t : ℝ) - s) / (s : ℝ)) ^ θ) *
        (heatKernel (4 * s) ((y : ℝ) - x) + heatKernel (4 * t) ((y : ℝ) - x)) := by
  rw [robinHeatKernel, robinHeatKernel, sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (add_le_add (abs_neumannHeatKernel_time_sub_le hs hst hθ hθ₁ x y)
    (mul_le_mul_of_nonneg_left (abs_robinCorrection_time_sub_le hs hst hθ hθ₁ (α - 1 / 2) x y)
      (mul_nonneg (by norm_num) (abs_nonneg _)))).trans_eq ?_
  ring

end HalfSpaceKPZ
