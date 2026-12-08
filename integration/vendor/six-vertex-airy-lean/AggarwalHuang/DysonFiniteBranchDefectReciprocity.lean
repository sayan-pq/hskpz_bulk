import AggarwalHuang.DysonArcBranchDefectReciprocity
import AggarwalHuang.DysonArcPrincipalLogSubIntegrability
import AggarwalHuang.DysonSimplePoleBranchDefect

/-! # Finite branch-defect reciprocity with principal-log integrability proved internally -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def nativeBranchDefectPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  V.integral (fun v => H v*nativeSimplePoleLogDefect U v)+
    U.integral (fun u => H u*nativeSimplePoleLogDefect V u)

theorem native_branch_defect_reciprocity_finite
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d ∧
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b ∧
    nativeBranchDefectPair U V H=
      -nativeDividedDifferencePair U V H-nativeEndpointLogPair U V H-nativeEndpointLogPair V U H := by
  have hLogUV (q : ℝ) (hq : q ∈ Icc a b) :=
    V.intervalIntegrable_mul_principalLog_sub_of_separated hcd H hH hHV (U.path q)
      (by rintro ⟨r,hr,he⟩;exact hNo q hq r hr he.symm)
  have hLogVU (r : ℝ) (hr : r ∈ Icc c d) :=
    U.intervalIntegrable_mul_principalLog_sub_of_separated hab H hH hHU (V.path r)
      (by rintro ⟨q,hq,he⟩;exact hNo q hq r hr he)
  have hUV : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*
      (Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))) volume c d :=
    ((hLogUV b (right_mem_Icc.mpr hab)).sub (hLogUV a (left_mem_Icc.mpr hab))).congr
      (fun r _ => by ring)
  have hVU : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*
      (Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))) volume a b :=
    ((hLogVU d (right_mem_Icc.mpr hcd)).sub (hLogVU c (left_mem_Icc.mpr hcd))).congr
      (fun q _ => by ring)
  exact native_branch_defect_reciprocity_finite_of_log_integrable hab hcd U V H hH hHU hHV hNo hUV hVU

theorem nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference
    {a b : ℝ} (U : DysonContourArc a b) (v : ℂ) :
    nativeReflectedSimplePoleLogDefect U v=
      nativeSimplePoleLogDefect U v-nativeSimplePoleLogDefect U.conjugate v := by
  unfold nativeReflectedSimplePoleLogDefect nativeSimplePoleLogDefect
  change _=(U.integral _-(Complex.log (v-U.path b)-Complex.log (v-U.path a)))-
    (U.conjugate.integral _-(Complex.log (v-(starRingEnd ℂ) (U.path b))-
      Complex.log (v-(starRingEnd ℂ) (U.path a))))
  ring

theorem native_reflected_branch_defect_reciprocity_finite
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hUpperU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hUpperV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    nativeBranchDefectPair U V H-nativeBranchDefectPair U V.conjugate H-
      nativeBranchDefectPair U.conjugate V H+nativeBranchDefectPair U.conjugate V.conjugate H=
      -(nativeDividedDifferencePair U V H-nativeDividedDifferencePair U V.conjugate H-
        nativeDividedDifferencePair U.conjugate V H+nativeDividedDifferencePair U.conjugate V.conjugate H)-
      ((nativeEndpointLogPair U V H+nativeEndpointLogPair V U H)-
        (nativeEndpointLogPair U V.conjugate H+nativeEndpointLogPair V.conjugate U H)-
        (nativeEndpointLogPair U.conjugate V H+nativeEndpointLogPair V U.conjugate H)+
        (nativeEndpointLogPair U.conjugate V.conjugate H+nativeEndpointLogPair V.conjugate U.conjugate H)) := by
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
  have hLL (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : U.conjugate.path q ≠ V.conjugate.path r := by
    intro he
    apply hNo q hq r hr
    have h := congrArg (starRingEnd ℂ) he
    simpa only [DysonContourArc.conjugate,starRingEnd_apply,star_star] using h
  have hUU := (native_branch_defect_reciprocity_finite hab hcd U V H hH hHU hHV hNo).2.2
  have hUL' := (native_branch_defect_reciprocity_finite hab hcd U V.conjugate H hH hHU hHVS hUL).2.2
  have hLU' := (native_branch_defect_reciprocity_finite hab hcd U.conjugate V H hH hHUS hHV hLU).2.2
  have hLL' := (native_branch_defect_reciprocity_finite hab hcd U.conjugate V.conjugate H hH hHUS hHVS hLL).2.2
  linear_combination hUU-hUL'-hLU'+hLL'

end
end AggarwalHuang
