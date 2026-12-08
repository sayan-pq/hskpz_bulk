import AggarwalHuang.RationalArmLogCutReflection

namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_rationalArmLogCut_conjugateIf_le_log_ratios {w v z : ℂ}
    (hw : w ≠ z) (hwStar : w ≠ conj z) (hv : v ≠ z) (hvStar : v ≠ conj z) (e f : Bool) :
    ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z‖ ≤
      |Real.log (‖w-conj z‖/‖w-z‖)|+|Real.log (‖v-conj z‖/‖v-z‖)|+4*Real.pi := by
  rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwStar))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)),
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvStar))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv))]
  simpa only [abs_sub_comm] using norm_rationalArmLogCut_conjugateIf_le_log_differences w v z e f

end
end AggarwalHuang
