import AggarwalHuang.DysonReflectedCauchyReciprocityFromL1
import AggarwalHuang.DysonFiniteBranchDefectReciprocity
import AggarwalHuang.DysonArcMeromorphicPrincipalLog

/-! # Exact finite branch-defect reciprocity through null crossing sets -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.intervalIntegrable_weighted_cauchy_outer_of_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (H : ℂ → ℂ) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹))) volume c d := by
  let J := (Icc a b) ×ˢ (Icc c d)
  have hBI : IntegrableOn (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹) J ((volume:Measure ℝ).prod volume) := by
    rw [IntegrableOn,←Measure.prod_restrict]
    exact hBase
  have hUC : ContinuousOn (fun p : ℝ × ℝ => U.velocity p.1) J :=
    hUV.comp continuousOn_fst (fun _ hp => hp.1)
  have hVC : ContinuousOn (fun p : ℝ × ℝ => V.velocity p.2) J :=
    hVV.comp continuousOn_snd (fun _ hp => hp.2)
  have hHC : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).comp continuousOn_snd (fun _ hp => hp.2)
  have hKI : Integrable (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*H (V.path p.2)*(U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    apply (hBI.mul_continuousOn ((hUC.mul hVC).mul hHC) (isCompact_Icc.prod isCompact_Icc)).congr
    exact ae_of_all _ fun p => by dsimp only [Pi.mul_apply];ring
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mpr
  apply hKI.integral_prod_right.congr
  exact ae_of_all _ fun r => by
    change (∫ q in Icc a b,U.velocity q*V.velocity r*H (V.path r)*(U.path q-V.path r)⁻¹)=
      V.velocity r*(H (V.path r)*(∫ q in a..b,U.velocity q*(U.path q-V.path r)⁻¹))
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by ring

theorem native_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hUMero : MeromorphicOn U.path (uIcc a b)) (hVMero : MeromorphicOn V.path (uIcc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d ∧
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b ∧
    nativeBranchDefectPair U V H=
      -nativeDividedDifferencePair U V H-nativeEndpointLogPair U V H-nativeEndpointLogPair V U H := by
  have hBaseVU : Integrable (fun p : ℝ × ℝ => (V.path p.1-U.path p.2)⁻¹)
      ((volume.restrict (Icc c d)).prod (volume.restrict (Icc a b))) := by
    apply hBase.swap.neg.congr
    exact ae_of_all _ fun p => by
      change -((U.path p.2-V.path p.1)⁻¹)=(V.path p.1-U.path p.2)⁻¹
      rw [show V.path p.1-U.path p.2=-(U.path p.2-V.path p.1) by ring,inv_neg]
  have hC₁ := U.intervalIntegrable_weighted_cauchy_outer_of_integrable hab hcd V hUV hVV H hHV hBase
  have hC₂ := V.intervalIntegrable_weighted_cauchy_outer_of_integrable hcd hab U hVV hUV H hHU hBaseVU
  have hLogUV (z : ℂ) := V.intervalIntegrable_mul_principalLog_of_meromorphic_path hcd hVV H hH hHV z
    (hVMero.sub analyticOnNhd_const.meromorphicOn)
  have hLogVU (z : ℂ) := U.intervalIntegrable_mul_principalLog_of_meromorphic_path hab hUV H hH hHU z
    (hUMero.sub analyticOnNhd_const.meromorphicOn)
  have hLog₁ : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*
      (Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))) volume c d :=
    ((hLogUV (U.path b)).sub (hLogUV (U.path a))).congr (fun r _ => by ring)
  have hLog₂ : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*
      (Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))) volume a b :=
    ((hLogVU (V.path d)).sub (hLogVU (V.path c))).congr (fun q _ => by ring)
  have hD₁ : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d :=
    (hC₁.sub hLog₁).congr (fun r _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hD₂ : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b :=
    (hC₂.sub hLog₂).congr (fun q _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hEq₁ : V.integral (fun v => H v*nativeSimplePoleLogDefect U v)=
      V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))-nativeEndpointLogPair U V H := by
    change (∫ r in c..d,V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r)))=
      (∫ r in c..d,V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹)))-
      ∫ r in c..d,V.velocity r*(H (V.path r)*(Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))
    rw [←intervalIntegral.integral_sub hC₁ hLog₁]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  have hEq₂ : U.integral (fun u => H u*nativeSimplePoleLogDefect V u)=
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))-nativeEndpointLogPair V U H := by
    change (∫ q in a..b,U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q)))=
      (∫ q in a..b,U.velocity q*(H (U.path q)*V.integral (fun v => (v-U.path q)⁻¹)))-
      ∫ q in a..b,U.velocity q*(H (U.path q)*(Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))
    rw [←intervalIntegral.integral_sub hC₂ hLog₂]
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  refine ⟨hD₁,hD₂,?_⟩
  rw [nativeBranchDefectPair,hEq₁,hEq₂]
  have hRec := U.cauchy_reciprocity_finite_of_cauchy_integrable hab hcd V hUV hVV H hHU hHV hBase hNo
  unfold nativeDividedDifferencePair
  linear_combination hRec

theorem native_reflected_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable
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
  have hUU := (native_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable hab hcd U V hUV hVV H hH hHU hHV hUMero hVMero hBase hNo).2.2
  have hUL' := (native_branch_defect_reciprocity_finite hab hcd U V.conjugate H hH hHU hHVS hUL).2.2
  have hLU' := (native_branch_defect_reciprocity_finite hab hcd U.conjugate V H hH hHUS hHV hLU).2.2
  have hLL' := (native_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable hab hcd U.conjugate V.conjugate hUVS hVVS H hH hHUS hHVS hUSMero hVSMero hBaseLL hNoLL).2.2
  linear_combination hUU-hUL'-hLU'+hLL'


end
end AggarwalHuang
