import AggarwalHuang.RationalArmLogCutRatioBound
import AggarwalHuang.DysonDampedSignedKernel

/-! # Principal endpoint logarithms under independent reflection -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_complexLog_le_abs_log_norm_add_pi (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [Complex.log_re,Complex.log_im]
    exact add_le_add_right (Complex.abs_arg_le_pi z) _)

theorem norm_rationalArmLogCut_le_sum_log_norms (w v z : ℂ) :
    ‖rationalArmLogCut w v z‖ ≤
      |Real.log ‖w-z‖|+|Real.log ‖w-conj z‖|+
        |Real.log ‖v-z‖|+|Real.log ‖v-conj z‖|+4*Real.pi := by
  have h₁ := norm_add_le (Complex.log (w-z)-Complex.log (v-z)-Complex.log (w-conj z)) (Complex.log (v-conj z))
  have h₂ := norm_sub_le (Complex.log (w-z)-Complex.log (v-z)) (Complex.log (w-conj z))
  have h₃ := norm_sub_le (Complex.log (w-z)) (Complex.log (v-z))
  have h₄ := norm_complexLog_le_abs_log_norm_add_pi (w-z)
  have h₅ := norm_complexLog_le_abs_log_norm_add_pi (w-conj z)
  have h₆ := norm_complexLog_le_abs_log_norm_add_pi (v-z)
  have h₇ := norm_complexLog_le_abs_log_norm_add_pi (v-conj z)
  dsimp only [rationalArmLogCut]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem abs_log_norm_conjugateIf_sub_le {w z : ℂ} {B : ℝ}
    (h₁ : |Real.log ‖w-z‖| ≤ B) (h₂ : |Real.log ‖w-conj z‖| ≤ B) (e : Bool) :
    |Real.log ‖dysonConjugateIf e w-z‖| ≤ B ∧
      |Real.log ‖dysonConjugateIf e w-conj z‖| ≤ B := by
  cases e
  · exact ⟨h₁,h₂⟩
  · change |Real.log ‖conj w-z‖| ≤ B ∧ |Real.log ‖conj w-conj z‖| ≤ B
    have hEq : ‖conj w-z‖=‖w-conj z‖ := by
      rw [←Complex.norm_conj (conj w-z),map_sub,Complex.conj_conj]
    rw [hEq,←map_sub,Complex.norm_conj]
    exact ⟨h₂,h₁⟩

theorem norm_rationalArmLogCut_conjugateIf_le {w v z : ℂ} {B D : ℝ}
    (hw : |Real.log ‖w-z‖| ≤ B) (hwStar : |Real.log ‖w-conj z‖| ≤ B)
    (hv : |Real.log ‖v-z‖| ≤ D) (hvStar : |Real.log ‖v-conj z‖| ≤ D) (e f : Bool) :
    ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z‖ ≤ 2*B+2*D+4*Real.pi := by
  obtain ⟨h₁,h₂⟩ := abs_log_norm_conjugateIf_sub_le hw hwStar e
  obtain ⟨h₃,h₄⟩ := abs_log_norm_conjugateIf_sub_le hv hvStar f
  exact (norm_rationalArmLogCut_le_sum_log_norms _ _ _).trans (by linarith only [h₁,h₂,h₃,h₄])

theorem norm_rationalArmLogCut_le_log_differences (w v z : ℂ) :
    ‖rationalArmLogCut w v z‖ ≤
      |Real.log ‖w-z‖-Real.log ‖w-conj z‖|+
        |Real.log ‖v-z‖-Real.log ‖v-conj z‖|+4*Real.pi := by
  have hRe := abs_add_le (Real.log ‖w-z‖-Real.log ‖w-conj z‖)
    (-(Real.log ‖v-z‖-Real.log ‖v-conj z‖))
  have hIm : |(rationalArmLogCut w v z).im| ≤ 4*Real.pi := by
    have h₁ := abs_add_le ((Complex.log (w-z)).im-(Complex.log (v-z)).im-
      (Complex.log (w-conj z)).im) (Complex.log (v-conj z)).im
    have h₂ := abs_sub ((Complex.log (w-z)).im-(Complex.log (v-z)).im) (Complex.log (w-conj z)).im
    have h₃ := abs_sub (Complex.log (w-z)).im (Complex.log (v-z)).im
    have h₄ := Complex.abs_arg_le_pi (w-z)
    have h₅ := Complex.abs_arg_le_pi (v-z)
    have h₆ := Complex.abs_arg_le_pi (w-conj z)
    have h₇ := Complex.abs_arg_le_pi (v-conj z)
    dsimp only [rationalArmLogCut]
    simp only [Complex.add_im,Complex.sub_im,Complex.log_im] at *
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hR : |(rationalArmLogCut w v z).re| ≤
      |Real.log ‖w-z‖-Real.log ‖w-conj z‖|+|Real.log ‖v-z‖-Real.log ‖v-conj z‖| := by
    simp only [abs_neg] at hRe
    convert hRe using 1
    congr 1
    dsimp only [rationalArmLogCut]
    simp only [Complex.add_re,Complex.sub_re,Complex.log_re]
    ring
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hR,hIm])

theorem abs_log_norm_sub_difference_conjugateIf (w z : ℂ) (e : Bool) :
    |Real.log ‖dysonConjugateIf e w-z‖-Real.log ‖dysonConjugateIf e w-conj z‖|=
      |Real.log ‖w-z‖-Real.log ‖w-conj z‖| := by
  cases e
  · rfl
  · change |Real.log ‖conj w-z‖-Real.log ‖conj w-conj z‖|=_
    have hEq : ‖conj w-z‖=‖w-conj z‖ := by
      rw [←Complex.norm_conj (conj w-z),map_sub,Complex.conj_conj]
    rw [hEq,←map_sub,Complex.norm_conj,abs_sub_comm]

theorem norm_rationalArmLogCut_conjugateIf_le_log_differences (w v z : ℂ) (e f : Bool) :
    ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z‖ ≤
      |Real.log ‖w-z‖-Real.log ‖w-conj z‖|+
        |Real.log ‖v-z‖-Real.log ‖v-conj z‖|+4*Real.pi := by
  simpa only [abs_log_norm_sub_difference_conjugateIf] using
    norm_rationalArmLogCut_le_log_differences (dysonConjugateIf e w) (dysonConjugateIf f v) z

end
end AggarwalHuang
