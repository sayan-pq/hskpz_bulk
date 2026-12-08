import AggarwalHuang.DysonDistinctAscentFiniteCauchy
import AggarwalHuang.DysonGlobalSteepArcs
import AggarwalHuang.DysonReflectedBranchCorrectionIntegrability
import AggarwalHuang.DysonPhaseCurveComplexAnalytic

/-! # Actual distinct-source ascents have integrable finite reflected corrections

No disjointness, crossing-nullity, finite-pole integrability, radius,
positive-height bound, or velocity estimate is assumed in this result.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_distinct_ascent_native_reflected_correction_integrable_and_eq
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let U := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
    let V := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    ∀ (H : ℂ → ℂ),Measurable H →
      ContinuousOn H (U '' Icc a b) → ContinuousOn H (V '' Icc c d) →
      ContinuousOn H ((fun q => (starRingEnd ℂ) (U q)) '' Icc a b) →
      ContinuousOn H ((fun r => (starRingEnd ℂ) (V r)) '' Icc c d) →
      IntervalIntegrable (fun r => B.velocity r*(H (B.path r)*nativeReflectedSimplePoleLogDefect A (B.path r))) volume c d ∧
      IntervalIntegrable (fun r => B.conjugate.velocity r*(H (B.conjugate.path r)*nativeReflectedSimplePoleLogDefect A (B.conjugate.path r))) volume c d ∧
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect B (A.path q))) volume a b ∧
      IntervalIntegrable (fun q => A.conjugate.velocity q*(H (A.conjugate.path q)*nativeReflectedSimplePoleLogDefect B (A.conjugate.path q))) volume a b ∧
      nativeReflectedBranchCorrectionPair A B H=
        -(nativeDividedDifferencePair A B H-nativeDividedDifferencePair A B.conjugate H-
          nativeDividedDifferencePair A.conjugate B H+nativeDividedDifferencePair A.conjugate B.conjugate H)-
        ((nativeEndpointLogPair A B H+nativeEndpointLogPair B A H)-
          (nativeEndpointLogPair A B.conjugate H+nativeEndpointLogPair B.conjugate A H)-
          (nativeEndpointLogPair A.conjugate B H+nativeEndpointLogPair B A.conjugate H)+
          (nativeEndpointLogPair A.conjugate B.conjugate H+nativeEndpointLogPair B.conjugate A.conjugate H)) := by
  intro U V A B H hH hHU hHV hHUS hHVS
  obtain ⟨hBase,_hStrong,hNo⟩ := dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
  have hAV : ContinuousOn A.velocity (Icc a b) := by
    exact (continuousOn_positiveCurveExtension_steep_velocity x ht hv₁ hMass₁ (σ:=1)
      (by norm_num) W hWUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hWPhase q)).mono
        (fun q hq => ha.trans_le hq.1)
  have hBV : ContinuousOn B.velocity (Icc c d) := by
    exact (continuousOn_positiveCurveExtension_steep_velocity x ht hv₂ hMass₂ (σ:=1)
      (by norm_num) Z hZUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZPhase q)).mono
        (fun r hr => hc.trans_le hr.1)
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hBU (r : ℝ) (hr : r ∈ Icc c d) : 0 < (B.path r).im := by
    have hr0 := hc.trans_le hr.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hr0]
      using hZUpper ⟨r,hr0⟩
  have hAA : AnalyticOnNhd ℝ U (uIcc a b) :=
    (analyticOnNhd_finiteDysonPhase_curve x ht hv₁ hMass₁ (σ:=1) (by norm_num) W hWUpper
      (fun q => by simpa only [one_mul] using hWPhase q)).mono
        (fun q hq => by rw [uIcc_of_le hab] at hq;exact ha.trans_le hq.1)
  have hBA : AnalyticOnNhd ℝ V (uIcc c d) :=
    (analyticOnNhd_finiteDysonPhase_curve x ht hv₂ hMass₂ (σ:=1) (by norm_num) Z hZUpper
      (fun q => by simpa only [one_mul] using hZPhase q)).mono
        (fun q hq => by rw [uIcc_of_le hcd] at hq;exact hc.trans_le hq.1)
  have hAAS : AnalyticOnNhd ℝ (fun q => (starRingEnd ℂ) (U q)) (uIcc a b) := fun q hq =>
    (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hAA q hq)
  have hBAS : AnalyticOnNhd ℝ (fun r => (starRingEnd ℂ) (V r)) (uIcc c d) := fun r hr =>
    (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hBA r hr)
  obtain ⟨h₁,h₂,h₃,h₄,hPair⟩ := native_reflected_branch_correction_integrable_and_eq_pairs hab hcd A B hAV hBV H hH
    hHU hHV hHUS hHVS hAU hBU hAA.meromorphicOn hBA.meromorphicOn hAAS.meromorphicOn hBAS.meromorphicOn hBase hNo
  have hRec := native_reflected_branch_defect_reciprocity_finite_of_meromorphic_cauchy_integrable hab hcd A B hAV hBV H hH
    hHU hHV hHUS hHVS hAU hBU hAA.meromorphicOn hBA.meromorphicOn hAAS.meromorphicOn hBAS.meromorphicOn hBase hNo
  exact ⟨h₁,h₂,h₃,h₄,hPair.trans hRec⟩

end
end AggarwalHuang
