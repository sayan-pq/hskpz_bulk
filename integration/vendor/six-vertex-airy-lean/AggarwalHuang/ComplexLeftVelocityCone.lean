import Mathlib.Analysis.Complex.Basic

/-! # A left-upper derivative has a controlled left-downward inverse velocity -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem complex_inv_left_velocity_cone {D : ℂ} (hRe : D.re < 0) (hIm : 0 ≤ D.im)
    (hCone : D.im ≤ -D.re) :
    (D⁻¹).re < 0 ∧ (D⁻¹).im ≤ 0 ∧ ‖D⁻¹‖ ≤ 2*(-(D⁻¹).re) := by
  have hNZ : D ≠ 0 := by intro he;rw [he,Complex.zero_re] at hRe;linarith
  have hNS : 0 < Complex.normSq D := Complex.normSq_pos.mpr hNZ
  have hVR : (D⁻¹).re < 0 := by rw [Complex.inv_re];exact div_neg_of_neg_of_pos hRe hNS
  have hVI : (D⁻¹).im ≤ 0 := by
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hIm) hNS.le
  have hOrder : (D⁻¹).re ≤ (D⁻¹).im := by
    rw [Complex.inv_re,Complex.inv_im]
    exact div_le_div_of_nonneg_right (by linarith only [hCone]) hNS.le
  refine ⟨hVR,hVI,?_⟩
  have h := Complex.norm_le_abs_re_add_abs_im (D⁻¹)
  rw [abs_of_neg hVR,abs_of_nonpos hVI] at h
  linarith only [h,hOrder]

end
end AggarwalHuang
