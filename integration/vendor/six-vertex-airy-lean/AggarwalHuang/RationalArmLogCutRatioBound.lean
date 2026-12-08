import AggarwalHuang.DysonGraphResidueLogCut

/-! # Norm bounds for the principal signed logarithmic endpoint cut -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_rationalArmLogCut_le_log_ratios {w v z : ℂ}
    (hw : w ≠ z) (hwStar : w ≠ conj z) (hv : v ≠ z) (hvStar : v ≠ conj z) :
    ‖rationalArmLogCut w v z‖ ≤
      |Real.log (‖w-conj z‖/‖w-z‖)|+
      |Real.log (‖v-conj z‖/‖v-z‖)|+4*Real.pi := by
  have hwN := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hwSN := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwStar)
  have hvN := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  have hvSN := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvStar)
  have hRe : |(rationalArmLogCut w v z).re| ≤
      |Real.log (‖w-conj z‖/‖w-z‖)|+|Real.log (‖v-conj z‖/‖v-z‖)| := by
    rw [Real.log_div hwSN hwN,Real.log_div hvSN hvN]
    dsimp only [rationalArmLogCut]
    simp only [Complex.sub_re,Complex.add_re,Complex.log_re]
    have h' := abs_add_le (-(Real.log ‖w-conj z‖-Real.log ‖w-z‖))
      (Real.log ‖v-conj z‖-Real.log ‖v-z‖)
    rw [abs_neg] at h'
    convert h' using 1
    congr 1
    ring
  have hIm : |(rationalArmLogCut w v z).im| ≤ 4*Real.pi := by
    have h₁ := abs_add_le ((Complex.log (w-z)).im-(Complex.log (v-z)).im-
      (Complex.log (w-conj z)).im) (Complex.log (v-conj z)).im
    have h₂ := abs_add_le ((Complex.log (w-z)).im-(Complex.log (v-z)).im)
      (-(Complex.log (w-conj z)).im)
    have h₃ := abs_add_le (Complex.log (w-z)).im (-(Complex.log (v-z)).im)
    simp only [←sub_eq_add_neg,abs_neg,Complex.log_im] at h₁ h₂ h₃
    have hA := Complex.abs_arg_le_pi (w-z)
    have hB := Complex.abs_arg_le_pi (v-z)
    have hC := Complex.abs_arg_le_pi (w-conj z)
    have hD := Complex.abs_arg_le_pi (v-conj z)
    dsimp only [rationalArmLogCut]
    simp only [Complex.add_im,Complex.sub_im,Complex.log_im]
    linarith only [h₁,h₂,h₃,hA,hB,hC,hD]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hRe,hIm])

end
end AggarwalHuang
