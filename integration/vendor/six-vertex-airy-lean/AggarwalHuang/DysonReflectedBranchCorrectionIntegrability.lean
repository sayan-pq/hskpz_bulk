import AggarwalHuang.DysonReflectedBranchCorrectionPair

/-! # Genuine finite integrability of the two reflected branch corrections -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem native_reflected_branch_correction_integrable_and_eq_pairs
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hUpperU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hUpperV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hUMero : MeromorphicOn U.path (uIcc a b)) (hVMero : MeromorphicOn V.path (uIcc c d))
    (hUSMero : MeromorphicOn U.conjugate.path (uIcc a b))
    (hVSMero : MeromorphicOn V.conjugate.path (uIcc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeReflectedSimplePoleLogDefect U (V.path r))) volume c d ∧
    IntervalIntegrable (fun r => V.conjugate.velocity r*(H (V.conjugate.path r)*nativeReflectedSimplePoleLogDefect U (V.conjugate.path r))) volume c d ∧
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeReflectedSimplePoleLogDefect V (U.path q))) volume a b ∧
    IntervalIntegrable (fun q => U.conjugate.velocity q*(H (U.conjugate.path q)*nativeReflectedSimplePoleLogDefect V (U.conjugate.path q))) volume a b ∧
    nativeReflectedBranchCorrectionPair U V H=
      nativeBranchDefectPair U V H-nativeBranchDefectPair U V.conjugate H-
        nativeBranchDefectPair U.conjugate V H+nativeBranchDefectPair U.conjugate V.conjugate H := by
  have hUL (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : U.path q ≠ V.conjugate.path r := by
    intro he
    have h := congrArg Complex.im he
    change (U.path q).im=-(V.path r).im at h
    linarith only [h,hUpperU q hq,hUpperV r hr]
  have hLU (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : U.conjugate.path q ≠ V.path r := by
    intro he
    have h := congrArg Complex.im he
    change -(U.path q).im=(V.path r).im at h
    linarith only [h,hUpperU q hq,hUpperV r hr]
  have hConj : Integrable (fun p : ℝ × ℝ => (starRingEnd ℂ) ((U.path p.1-V.path p.2)⁻¹))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hBase
  have hBaseLL : Integrable (fun p : ℝ × ℝ => (U.conjugate.path p.1-V.conjugate.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    apply hConj.congr
    exact ae_of_all _ fun p => by simp only [DysonContourArc.conjugate,map_inv₀,map_sub]
  have hNoLL : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      U.conjugate.path p.1 ≠ V.conjugate.path p.2 := by
    filter_upwards [hNo] with p hp
    intro he
    apply hp
    have h := congrArg (starRingEnd ℂ) he
    simpa only [DysonContourArc.conjugate,starRingEnd_apply,star_star] using h
  have hUVS : ContinuousOn U.conjugate.velocity (Icc a b) := Complex.continuous_conj.comp_continuousOn hUV
  have hVVS : ContinuousOn V.conjugate.velocity (Icc c d) := Complex.continuous_conj.comp_continuousOn hVV
  have hUU := (native_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable hab hcd U V hUV hVV H hH hHU hHV hUMero hVMero hBase hNo)
  have hUL' := (native_branch_defect_reciprocity_finite hab hcd U V.conjugate H hH hHU hHVS hUL)
  have hLU' := (native_branch_defect_reciprocity_finite hab hcd U.conjugate V H hH hHUS hHV hLU)
  have hLL' := (native_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable hab hcd U.conjugate V.conjugate hUVS hVVS H hH hHUS hHVS hUSMero hVSMero hBaseLL hNoLL)
  exact ⟨(U.integral_mul_reflected_defect_eq_sub V H hUU.1 hLU'.1).1,
    (U.integral_mul_reflected_defect_eq_sub V.conjugate H hUL'.1 hLL'.1).1,
    (V.integral_mul_reflected_defect_eq_sub U H hUU.2.1 hUL'.2.1).1,
    (V.integral_mul_reflected_defect_eq_sub U.conjugate H hLU'.2.1 hLL'.2.1).1,
    nativeReflectedBranchCorrectionPair_eq_four_defect_pairs U V H
      hUU.1 hLU'.1 hUL'.1 hLL'.1 hUU.2.1 hUL'.2.1 hLU'.2.1 hLL'.2.1⟩

end
end AggarwalHuang
