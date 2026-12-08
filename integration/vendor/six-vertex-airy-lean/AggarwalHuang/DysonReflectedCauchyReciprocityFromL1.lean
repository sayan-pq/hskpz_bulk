import AggarwalHuang.DysonArcCauchyReciprocityCrossings
import AggarwalHuang.DysonReflectedCauchyReciprocity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Finite weighted native reciprocity from genuine Cauchy L1 and null crossings -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.cauchy_reciprocity_finite_of_cauchy_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (H : ℂ → ℂ) (hHU : ContinuousOn H (U.path '' Icc a b))
    (hHV : ContinuousOn H (V.path '' Icc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNoRestr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2) :
    V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      -V.integral (fun v => U.integral (fun u => dslope H u v)) := by
  let J := (Icc a b) ×ˢ (Icc c d)
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hBI : IntegrableOn (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹) J
      ((volume:Measure ℝ).prod volume) := by
    rw [IntegrableOn,←Measure.prod_restrict]
    exact hBase
  have hUC : ContinuousOn (fun p : ℝ × ℝ => U.velocity p.1) J :=
    hUV.comp continuousOn_fst (fun _ hp => hp.1)
  have hVC : ContinuousOn (fun p : ℝ × ℝ => V.velocity p.2) J :=
    hVV.comp continuousOn_snd (fun _ hp => hp.2)
  have hHU' : ContinuousOn (fun p : ℝ × ℝ => H (U.path p.1)) J :=
    (hHU.comp U.continuousOn_path (mapsTo_image _ _)).comp continuousOn_fst (fun _ hp => hp.1)
  have hHV' : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).comp continuousOn_snd (fun _ hp => hp.2)
  have hI₁ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (V.path p.2)/(U.path p.1-V.path p.2))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    apply (hBI.mul_continuousOn ((hUC.mul hVC).mul hHV') (isCompact_Icc.prod isCompact_Icc)).congr
    exact ae_of_all _ fun p => by dsimp only [Pi.mul_apply];simp only [div_eq_mul_inv];ring
  have hI₂ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (U.path p.1)/(V.path p.2-U.path p.1))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    have hNeg : IntegrableOn (fun p : ℝ × ℝ => -(U.path p.1-V.path p.2)⁻¹) J
        ((volume:Measure ℝ).prod volume) := hBI.neg
    apply (hNeg.mul_continuousOn ((hUC.mul hVC).mul hHU') (isCompact_Icc.prod isCompact_Icc)).congr
    exact ae_of_all _ fun p => by
      dsimp only [Pi.mul_apply,Pi.neg_apply]
      rw [show V.path p.2-U.path p.1=-(U.path p.1-V.path p.2) by ring]
      simp only [div_eq_mul_inv,inv_neg]
      ring
  have hNo : ∀ᵐ p : ℝ × ℝ ∂((volume:Measure ℝ).prod volume),p ∈ J → U.path p.1 ≠ V.path p.2 := by
    apply (ae_restrict_iff' hJ).mp
    rw [←Measure.prod_restrict]
    exact hNoRestr
  exact U.cauchy_reciprocity_finite_of_integrable_null_crossings hab hcd V H hI₁ hI₂ hNo


theorem native_reflected_cauchy_reciprocity_finite_of_cauchy_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hUpperU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hUpperV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNoRestr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2) :
    nativeCauchyReciprocityPair U V H-nativeCauchyReciprocityPair U V.conjugate H-
      nativeCauchyReciprocityPair U.conjugate V H+nativeCauchyReciprocityPair U.conjugate V.conjugate H=
      -(nativeDividedDifferencePair U V H-nativeDividedDifferencePair U V.conjugate H-
        nativeDividedDifferencePair U.conjugate V H+nativeDividedDifferencePair U.conjugate V.conjugate H) := by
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
    filter_upwards [hNoRestr] with p hp
    intro he
    apply hp
    have h := congrArg (starRingEnd ℂ) he
    simpa only [DysonContourArc.conjugate,starRingEnd_apply,star_star] using h
  have hUVS : ContinuousOn U.conjugate.velocity (Icc a b) := Complex.continuous_conj.comp_continuousOn hUV
  have hVVS : ContinuousOn V.conjugate.velocity (Icc c d) := Complex.continuous_conj.comp_continuousOn hVV
  have hUU := U.cauchy_reciprocity_finite_of_cauchy_integrable hab hcd V hUV hVV H hHU hHV hBase hNoRestr
  have hLL := U.conjugate.cauchy_reciprocity_finite_of_cauchy_integrable hab hcd V.conjugate hUVS hVVS H hHUS hHVS hBaseLL hNoLL
  have hUL' := U.cauchy_reciprocity_finite hab hcd V.conjugate H hH hHU hHVS hUL
  have hLU' := U.conjugate.cauchy_reciprocity_finite hab hcd V H hH hHUS hHV hLU
  unfold nativeCauchyReciprocityPair nativeDividedDifferencePair
  linear_combination hUU-hUL'-hLU'+hLL

end
end AggarwalHuang
