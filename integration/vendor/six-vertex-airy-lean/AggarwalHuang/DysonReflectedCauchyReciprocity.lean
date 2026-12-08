import AggarwalHuang.DysonArcCauchyReciprocity
import AggarwalHuang.DysonTiltedEnclosingContour

/-! # Finite Cauchy reciprocity retaining all four upper/lower sectors -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

def nativeCauchyReciprocityPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
    U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))

def nativeDividedDifferencePair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  V.integral (fun v => U.integral (fun u => dslope H u v))

theorem native_reflected_cauchy_reciprocity_finite
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hUpperU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hUpperV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    nativeCauchyReciprocityPair U V H-
      nativeCauchyReciprocityPair U V.conjugate H-
      nativeCauchyReciprocityPair U.conjugate V H+
      nativeCauchyReciprocityPair U.conjugate V.conjugate H=
      -(nativeDividedDifferencePair U V H-
        nativeDividedDifferencePair U V.conjugate H-
        nativeDividedDifferencePair U.conjugate V H+
        nativeDividedDifferencePair U.conjugate V.conjugate H) := by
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
  have hUU := U.cauchy_reciprocity_finite hab hcd V H hH hHU hHV hNo
  have hUL' := U.cauchy_reciprocity_finite hab hcd V.conjugate H hH hHU hHVS hUL
  have hLU' := U.conjugate.cauchy_reciprocity_finite hab hcd V H hH hHUS hHV hLU
  have hLL' := U.conjugate.cauchy_reciprocity_finite hab hcd V.conjugate H hH hHUS hHVS hLL
  unfold nativeCauchyReciprocityPair nativeDividedDifferencePair
  linear_combination hUU-hUL'-hLU'+hLL'

end
end AggarwalHuang
