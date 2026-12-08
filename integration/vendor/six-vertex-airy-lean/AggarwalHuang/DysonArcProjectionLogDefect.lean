import AggarwalHuang.DysonArcProjectionSlit
import AggarwalHuang.DysonArcRotatedLogDefect
import AggarwalHuang.DysonFiniteBranchDefectReciprocity

/-! # Quantitative native log defects from an actual injective projection -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem norm_nativeSimplePoleLogDefect_le_four_pi_of_projection {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) (d : ℂ) (hd : d ≠ 0)
    (hProj : InjOn (fun q => (U.path q/d).re) (Icc a b)) {v : ℂ}
    (hNo : v ∉ U.path '' Icc a b) :
    ‖nativeSimplePoleLogDefect U v‖ ≤ 4*Real.pi := by
  obtain ⟨α,hα,hSlit⟩ := U.exists_slit_rotation_of_injOn_real_projection hd hProj hNo
  exact norm_nativeSimplePoleLogDefect_le_of_rotated_slit hab U v α hα hSlit

theorem nativeSimplePoleLogDefect_re_eq_zero_of_projection {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) (d : ℂ) (hd : d ≠ 0)
    (hProj : InjOn (fun q => (U.path q/d).re) (Icc a b)) {v : ℂ}
    (hNo : v ∉ U.path '' Icc a b) :
    (nativeSimplePoleLogDefect U v).re=0 := by
  obtain ⟨α,hα,hSlit⟩ := U.exists_slit_rotation_of_injOn_real_projection hd hProj hNo
  exact nativeSimplePoleLogDefect_re_eq_zero_of_rotated_slit hab U v α hα hSlit

theorem nativeSimplePoleLogDefect_conjugate_eq_zero_of_upper {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) {v : ℂ} (hvUpper : 0 < v.im)
    (hUUpper : ∀ q ∈ Icc a b,0 < (U.path q).im) :
    nativeSimplePoleLogDefect U.conjugate v=0 := by
  have hSlit (q : ℝ) (hq : q ∈ Icc a b) : (-1:ℂ)*(U.conjugate.path q-v) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    apply Or.inr
    have hIm : 0 < (v-conj (U.path q)).im := by
      simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add]
      exact add_pos hvUpper (hUUpper q hq)
    rw [neg_one_mul, neg_sub]
    exact hIm.ne'
  have hI := U.conjugate.integral_simplePole_of_slit hab v (-1) (by norm_num) hSlit
  simp only [neg_one_mul,neg_sub] at hI
  unfold nativeSimplePoleLogDefect
  rw [hI,sub_self]

theorem norm_nativeReflectedSimplePoleLogDefect_le_four_pi_of_projection {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) (d : ℂ) (hd : d ≠ 0)
    (hProj : InjOn (fun q => (U.path q/d).re) (Icc a b)) {v : ℂ}
    (hvUpper : 0 < v.im) (hUUpper : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hNo : v ∉ U.path '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect U v‖ ≤ 4*Real.pi := by
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,
    nativeSimplePoleLogDefect_conjugate_eq_zero_of_upper hab U hvUpper hUUpper,sub_zero]
  exact norm_nativeSimplePoleLogDefect_le_four_pi_of_projection hab U d hd hProj hNo

end
end AggarwalHuang
