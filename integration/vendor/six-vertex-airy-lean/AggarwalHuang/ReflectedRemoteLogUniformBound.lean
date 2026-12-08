import AggarwalHuang.ReflectedRemoteLogDifference
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A uniform bound retaining the right-end logarithm branch jump -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_reflected_remote_log_difference_le_right_add_two_pi
    {R : ℝ} (hR : 0 < R) {v z : ℂ} (hGap : R ≤ z.re-v.re) :
    ‖Complex.log (v-z)-Complex.log (v-conj z)‖ ≤ 2*|z.im|/R+2*Real.pi := by
  have hHalf := norm_complex_log_difference_le_of_re_ge hR
    (by simpa only [Complex.neg_re,Complex.sub_re,neg_sub] using hGap : R ≤ (-(v-z)).re)
    (by simpa only [Complex.neg_re,Complex.sub_re,Complex.conj_re,neg_sub] using hGap : R ≤ (-(v-conj z)).re)
  have hNum : -(v-z)-(-(v-conj z))=z-conj z := by ring
  rw [hNum,norm_sub_conj_eq_two_mul_abs_im] at hHalf
  have hRe : |(Complex.log (v-z)-Complex.log (v-conj z)).re| ≤ 2*|z.im|/R := by
    have h := (Complex.abs_re_le_norm (Complex.log (-(v-z))-Complex.log (-(v-conj z)))).trans hHalf
    simpa only [Complex.sub_re,Complex.log_re,norm_neg] using h
  have hIm : |(Complex.log (v-z)-Complex.log (v-conj z)).im| ≤ 2*Real.pi := by
    simp only [Complex.sub_im,Complex.log_im]
    exact (abs_sub _ _).trans (by linarith only [Complex.abs_arg_le_pi (v-z),Complex.abs_arg_le_pi (v-conj z)])
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hRe hIm)

theorem norm_reflected_remote_log_difference_le_nine_of_half_real_gap
    {v z : ℂ} (hFar : 2 ≤ |z.re|) (hHeight : |z.im| ≤ 1/2)
    (hv : |v.re| ≤ |z.re|/2) :
    ‖Complex.log (v-z)-Complex.log (v-conj z)‖ ≤ 9 := by
  have hR : 0 < |z.re|/2 := by linarith only [hFar]
  have hBudget : 2*|z.im|/(|z.re|/2) ≤ 1 := by
    apply (div_le_one hR).mpr
    linarith only [hFar,hHeight]
  by_cases hLeft : z.re ≤ 0
  · have hGap : |z.re|/2 ≤ v.re-z.re := by
      have h := neg_le_abs v.re
      rw [abs_of_nonpos hLeft] at hv ⊢
      linarith only [hv,h]
    exact (norm_reflected_remote_log_difference_le_left hR hGap).trans (hBudget.trans (by norm_num))
  · have hGap : |z.re|/2 ≤ z.re-v.re := by
      rw [abs_of_nonneg (lt_of_not_ge hLeft).le] at hv ⊢
      linarith only [hv,le_abs_self v.re]
    have h := norm_reflected_remote_log_difference_le_right_add_two_pi hR hGap
    linarith only [h,hBudget,Real.pi_lt_four]

end
end AggarwalHuang
