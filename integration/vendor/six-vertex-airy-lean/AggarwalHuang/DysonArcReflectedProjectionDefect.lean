import AggarwalHuang.DysonArcProjectionLogDefect
import AggarwalHuang.DysonArcPoleDefectMeasurable

/-! # Reflected projection defects at upper, lower, and real observation points -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem norm_nativeReflectedSimplePoleLogDefect_le_eight_pi_of_real_projection {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b)
    (hProj : InjOn (fun q => (U.path q).re) (Icc a b)) {v : ℂ}
    (hNo : v ∉ U.path '' Icc a b)
    (hNoConj : v ∉ U.conjugate.path '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect U v‖ ≤ 8*Real.pi := by
  have hProj' : InjOn (fun q => (U.path q/(1:ℂ)).re) (Icc a b) := by
    simpa only [div_one] using hProj
  have hConjProj : InjOn (fun q => (U.conjugate.path q/(1:ℂ)).re) (Icc a b) := by
    simpa only [div_one,DysonContourArc.conjugate,Complex.conj_re] using hProj
  have h₁ := norm_nativeSimplePoleLogDefect_le_four_pi_of_projection hab U 1 one_ne_zero hProj' hNo
  have h₂ := norm_nativeSimplePoleLogDefect_le_four_pi_of_projection hab U.conjugate 1 one_ne_zero hConjProj hNoConj
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
  exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

end
end AggarwalHuang
