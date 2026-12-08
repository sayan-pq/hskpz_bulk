import AggarwalHuang.DysonGlobalRadialAscent
import AggarwalHuang.DysonContourSubarcs

/-!
# Exact oriented integral of a positive-side cut through a zero
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem c1DysonContourArc_integral_positive_cut (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (F G : ℂ → ℂ)
    (hCut : ∀ r,F (S r)=if 0 < r then G (S r) else 0) (hZero : G (S 0)=0)
    (hCont : ContinuousOn F (S '' Icc a b)) :
    (c1DysonContourArc S hDiff hDeriv a b).integral F=
      (c1DysonContourArc S hDiff hDeriv 0 b).integral G := by
  let δ := c1DysonContourArc S hDiff hDeriv a b
  have hSplit := δ.integral_eq_add_subarcs ha hb hCont
  have hLeft : (δ.subarc le_rfl ha hb).integral F=0 := by
    unfold DysonContourArc.integral
    calc
      _ = ∫ r in a..0,(0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha] at hr
        change deriv S r*F (S r)=0
        rw [hCut r,if_neg (not_lt.mpr hr.2),mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hRight : (δ.subarc ha hb le_rfl).integral F=
      (c1DysonContourArc S hDiff hDeriv 0 b).integral G := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb] at hr
    change deriv S r*F (S r)=deriv S r*G (S r)
    rw [hCut r]
    by_cases he : r=0
    · subst r
      simp only [lt_self_iff_false,if_false,hZero]
    · rw [if_pos (lt_of_le_of_ne hr.1 (Ne.symm he))]
  rw [hLeft,hRight,zero_add] at hSplit
  exact hSplit

end

end AggarwalHuang
