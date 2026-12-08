import AggarwalHuang.DysonArcBranchDefectReciprocity

/-! # Native logarithmic defects along an actual rotated slit -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem rotated_log_endpoint_difference_re {α p q : ℂ}
    (hα : α ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (Complex.log (α*p)-Complex.log (α*q)-
      (Complex.log (-p)-Complex.log (-q))).re=0 := by
  simp only [Complex.sub_re,Complex.log_re,norm_mul,norm_neg,
    Real.log_mul (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr hp),
    Real.log_mul (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr hq)]
  ring

theorem norm_rotated_log_endpoint_difference_le {α p q : ℂ}
    (hα : α ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ‖Complex.log (α*p)-Complex.log (α*q)-
      (Complex.log (-p)-Complex.log (-q))‖ ≤ 4*Real.pi := by
  let D := Complex.log (α*p)-Complex.log (α*q)-(Complex.log (-p)-Complex.log (-q))
  have hReal : D.re=0 := rotated_log_endpoint_difference_re hα hp hq
  have hFirst : |(α*p).arg-(α*q).arg| ≤ 2*Real.pi :=
    (abs_sub _ _).trans (by linarith only [Complex.abs_arg_le_pi (α*p),Complex.abs_arg_le_pi (α*q)])
  have hSecond : |(-p).arg-(-q).arg| ≤ 2*Real.pi :=
    (abs_sub _ _).trans (by linarith only [Complex.abs_arg_le_pi (-p),Complex.abs_arg_le_pi (-q)])
  have hImag : |D.im| ≤ 4*Real.pi := by
    change |(Complex.log (α*p)-Complex.log (α*q)-(Complex.log (-p)-Complex.log (-q))).im| ≤ _
    simp only [Complex.sub_im,Complex.log_im]
    exact (abs_sub _ _).trans (by linarith only [hFirst,hSecond])
  have hNorm := Complex.norm_le_abs_re_add_abs_im D
  rw [hReal,abs_zero,zero_add] at hNorm
  exact hNorm.trans hImag

theorem nativeSimplePoleLogDefect_re_eq_zero_of_rotated_slit {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) (v α : ℂ) (hα : α ≠ 0)
    (hSlit : ∀ q ∈ Icc a b,α*(U.path q-v) ∈ Complex.slitPlane) :
    (nativeSimplePoleLogDefect U v).re=0 := by
  have hNo (q : ℝ) (hq : q ∈ Icc a b) : U.path q-v ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero (hSlit q hq) (by rw [h,mul_zero])
  unfold nativeSimplePoleLogDefect
  rw [U.integral_simplePole_of_slit hab v α hα hSlit]
  have hB : v-U.path b= -(U.path b-v) := by ring
  have hA : v-U.path a= -(U.path a-v) := by ring
  rw [hB,hA]
  exact rotated_log_endpoint_difference_re hα (hNo b ⟨hab,le_rfl⟩) (hNo a ⟨le_rfl,hab⟩)

theorem norm_nativeSimplePoleLogDefect_le_of_rotated_slit {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) (v α : ℂ) (hα : α ≠ 0)
    (hSlit : ∀ q ∈ Icc a b,α*(U.path q-v) ∈ Complex.slitPlane) :
    ‖nativeSimplePoleLogDefect U v‖ ≤ 4*Real.pi := by
  have hNo (q : ℝ) (hq : q ∈ Icc a b) : U.path q-v ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero (hSlit q hq) (by rw [h,mul_zero])
  unfold nativeSimplePoleLogDefect
  rw [U.integral_simplePole_of_slit hab v α hα hSlit]
  have hB : v-U.path b= -(U.path b-v) := by ring
  have hA : v-U.path a= -(U.path a-v) := by ring
  rw [hB,hA]
  exact norm_rotated_log_endpoint_difference_le hα (hNo b ⟨hab,le_rfl⟩) (hNo a ⟨le_rfl,hab⟩)

end
end AggarwalHuang
