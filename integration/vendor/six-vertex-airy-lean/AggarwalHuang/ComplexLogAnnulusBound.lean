import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Logarithm differences on a common annulus have no spurious logarithmic scale -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem norm_complex_log_sub_le_of_common_annulus {z w : ℂ} {r R : ℝ}
    (hr : 0 < r) (hzL : r ≤ ‖z‖) (hzU : ‖z‖ ≤ R)
    (hwL : r ≤ ‖w‖) (hwU : ‖w‖ ≤ R) :
    ‖Complex.log z-Complex.log w‖ ≤ Real.log R-Real.log r+2*Real.pi := by
  have hz : 0 < ‖z‖ := hr.trans_le hzL
  have hw : 0 < ‖w‖ := hr.trans_le hwL
  have hzLo := Real.log_le_log hr hzL
  have hzHi := Real.log_le_log hz hzU
  have hwLo := Real.log_le_log hr hwL
  have hwHi := Real.log_le_log hw hwU
  have hRe : |Real.log ‖z‖-Real.log ‖w‖| ≤ Real.log R-Real.log r :=
    abs_le.mpr ⟨by linarith only [hzLo,hwHi],by linarith only [hzHi,hwLo]⟩
  have hIm : |Complex.arg z-Complex.arg w| ≤ 2*Real.pi :=
    (abs_sub _ _).trans (by linarith only [Complex.abs_arg_le_pi z,Complex.abs_arg_le_pi w])
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z-Complex.log w)
  simp only [Complex.sub_re,Complex.sub_im,Complex.log_re,Complex.log_im] at h
  linarith only [h,hRe,hIm]

end
end AggarwalHuang
