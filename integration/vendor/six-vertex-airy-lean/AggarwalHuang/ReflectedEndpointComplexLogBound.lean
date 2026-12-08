import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Principal endpoint logarithms with all independent reflections -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_complex_log_le_abs_real_log_norm_add_pi (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re,Complex.log_im] at h
  exact h.trans (add_le_add_right (Complex.abs_arg_le_pi z) _)

theorem abs_log_norm_signed_sub_le {v z : ℂ} {B D : ℝ}
    (hSame : |Real.log ‖v-z‖| ≤ B) (hCross : |Real.log ‖v-conj z‖| ≤ D)
    (hDB : D ≤ B) (e f : Bool) :
    |Real.log ‖dysonConjugateIf e v-dysonConjugateIf f z‖| ≤ B := by
  cases e <;> cases f
  · exact hSame
  · exact hCross.trans hDB
  · change |Real.log ‖conj v-z‖| ≤ B
    rw [←Complex.norm_conj (conj v-z)]
    simp only [map_sub,Complex.conj_conj]
    exact hCross.trans hDB
  · change |Real.log ‖conj v-conj z‖| ≤ B
    simpa only [←map_sub,Complex.norm_conj] using hSame

theorem norm_complex_log_signed_sub_le_shifted_majorant
    {v z : ℂ} {C r c : ℝ} (hC : 11 ≤ C) (hr : 0 ≤ r)
    (hSame : |Real.log ‖v-z‖| ≤ C+11*r+|Real.log (|r-c|)|)
    (hCross : |Real.log ‖v-conj z‖| ≤ C+11*r) (e f : Bool) :
    ‖Complex.log (dysonConjugateIf e v-dysonConjugateIf f z)‖ ≤
      2*(C+11*r+|Real.log (|r-c|)|) := by
  have hLog := abs_log_norm_signed_sub_le hSame hCross
    (le_add_of_nonneg_right (abs_nonneg (Real.log (|r-c|)))) e f
  have h := norm_complex_log_le_abs_real_log_norm_add_pi
    (dysonConjugateIf e v-dysonConjugateIf f z)
  linarith only [h,hLog,hC,hr,abs_nonneg (Real.log (|r-c|)),Real.pi_lt_four]

end
end AggarwalHuang
