import Mathlib.Analysis.Complex.Basic

/-!
# Quotients of complex numbers close to one
-/

namespace AggarwalHuang

open Complex

theorem norm_div_sub_one_le_third {a b : ℂ}
    (ha : ‖a-1‖ ≤ (1/8:ℝ)) (hb : ‖b-1‖ ≤ (1/8:ℝ)) :
    ‖a/b-1‖ ≤ (1/3:ℝ) := by
  have hTriangle : (1:ℝ) ≤ ‖b-1‖+‖b‖ := by
    have h := norm_sub_le b (b-1)
    simpa only [sub_sub_cancel,norm_one,add_comm] using h
  have hLower : (7/8:ℝ) ≤ ‖b‖ := by linarith only [hTriangle,hb]
  have hBpos : 0 < ‖b‖ := by linarith only [hLower]
  have hBne : b ≠ 0 := norm_pos_iff.mp hBpos
  have hDiff : ‖a-b‖ ≤ (1/4:ℝ) := by
    have h := norm_sub_le (a-1) (b-1)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h,ha,hb]
  have hEq : a/b-1=(a-b)/b := by field_simp
  rw [hEq,norm_div]
  apply (div_le_iff₀ hBpos).mpr
  linarith only [hDiff,hLower]

end AggarwalHuang
