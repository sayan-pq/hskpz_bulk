import AggarwalHuang.DysonDividedDifferenceNegConjugate
import AggarwalHuang.DysonGraphCountCorrectionFourEndpointIdentity
import AggarwalHuang.DysonNegConjugateAscentArc

/-! # Actual finite RIGHT reciprocity with the rotated endpoint convention retained -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

/-- This is the full eight-log endpoint term with the exact right convention.
The negative conjugation of every log argument is retained. -/
def nativeRightReflectedEndpointLogPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  conj (nativeReflectedEndpointLogPair U.negConj V.negConj (dysonNegConjugateFunction H))

private theorem continuousOn_negConjugateFunction_curve_image {P : ℝ → ℂ} {J : Set ℝ}
    {H : ℂ → ℂ} (hH : ContinuousOn H (P '' J)) :
    ContinuousOn (dysonNegConjugateFunction H) ((fun q => -conj (P q)) '' J) := by
  have hT : Continuous (fun z : ℂ => -conj z) := Complex.continuous_conj.neg
  have hMaps : MapsTo (fun z : ℂ => -conj z) ((fun q => -conj (P q)) '' J) (P '' J) := by
    rintro z ⟨q,hq,rfl⟩
    exact ⟨q,hq,by simp only [map_neg,Complex.conj_conj,neg_neg]⟩
  exact (Complex.continuous_conj.comp_continuousOn (hH.comp hT.continuousOn hMaps)).neg

private theorem intervalIntegrable_right_defect_of_mirror {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hI : IntervalIntegrable (fun r => V.negConj.velocity r*(dysonNegConjugateFunction H (V.negConj.path r)*
      nativeReflectedSimplePoleLogDefect U.negConj (V.negConj.path r))) volume c d) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeRightReflectedSimplePoleLogDefect U (V.path r))) volume c d := by
  apply (V.intervalIntegrable_negConj_integrand_iff
    (fun v => H v*nativeRightReflectedSimplePoleLogDefect U v)
    (fun v => dysonNegConjugateFunction H v*nativeReflectedSimplePoleLogDefect U.negConj v) ?_).mp hI
  intro q _
  rw [dysonNegConjugateFunction_neg_conj]
  simp only [nativeRightReflectedSimplePoleLogDefect,map_mul,Complex.conj_conj]
  ring

theorem dyson_distinct_ascent_native_right_correction_integrable_and_eq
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
      ContinuousOn H ((fun q => conj (U q)) '' Icc a b) →
      ContinuousOn H ((fun r => conj (V r)) '' Icc c d) →
      IntervalIntegrable (fun r => B.velocity r*(H (B.path r)*nativeRightReflectedSimplePoleLogDefect A (B.path r))) volume c d ∧
      IntervalIntegrable (fun r => B.conjugate.velocity r*(H (B.conjugate.path r)*nativeRightReflectedSimplePoleLogDefect A (B.conjugate.path r))) volume c d ∧
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeRightReflectedSimplePoleLogDefect B (A.path q))) volume a b ∧
      IntervalIntegrable (fun q => A.conjugate.velocity q*(H (A.conjugate.path q)*nativeRightReflectedSimplePoleLogDefect B (A.conjugate.path q))) volume a b ∧
      nativeRightReflectedBranchCorrectionPair A B H=
        -nativeReflectedDividedDifferencePair A B H-nativeRightReflectedEndpointLogPair A B H := by
  intro U V A B H hH hHU hHV hHUS hHVS
  have hMassN₁ : dysonHeightMass (fun i => -x i) (-u₁) v₁=t⁻¹ := by
    simpa only [dysonHeightMass_neg_source] using hMass₁
  have hMassN₂ : dysonHeightMass (fun i => -x i) (-u₂) v₂=t⁻¹ := by
    simpa only [dysonHeightMass_neg_source] using hMass₂
  have hNObs : dysonGraphEdge t (fun i => -x i) (-u₁) v₁ ≠
      dysonGraphEdge t (fun i => -x i) (-u₂) v₂ := by
    simpa [dysonGraphEdge_neg_source] using hObs
  have hNExt (Q : C(Ioi (0:ℝ),ℂ)) (u v q : ℝ) :
      positiveCurveExtension (negConjugatePhaseCurve Q) (stieltjesSpectralPoint (-u) v) q=
        -conj (positiveCurveExtension Q (stieltjesSpectralPoint u v) q) := by
    rw [stieltjesSpectralPoint_neg_re,positiveCurveExtension_negConjugatePhaseCurve]
  have hHM : Measurable (dysonNegConjugateFunction H) :=
    (Complex.continuous_conj.measurable.comp (hH.comp Complex.continuous_conj.neg.measurable)).neg
  have hMirror := dyson_distinct_ascent_native_reflected_correction_integrable_and_eq
    (fun i => -x i) ht hv₁ hv₂ hMassN₁ hMassN₂ hNObs
    (negConjugatePhaseCurve W) (negConjugatePhaseCurve Z)
    (negConjugatePhaseCurve_upper W hWUpper) (negConjugatePhaseCurve_upper Z hZUpper)
    (negConjugatePhaseCurve_ascent_phase x t u₁ v₁ hv₁ W hWUpper hWPhase)
    (negConjugatePhaseCurve_ascent_phase x t u₂ v₂ hv₂ Z hZUpper hZPhase)
    ha hab hc hcd (dysonNegConjugateFunction H) hHM
    (by simpa only [hNExt] using continuousOn_negConjugateFunction_curve_image hHU)
    (by simpa only [hNExt] using continuousOn_negConjugateFunction_curve_image hHV)
    (by simpa only [hNExt,map_neg,Complex.conj_conj] using continuousOn_negConjugateFunction_curve_image hHUS)
    (by simpa only [hNExt,map_neg,Complex.conj_conj] using continuousOn_negConjugateFunction_curve_image hHVS)
  have hAN := dysonGlobalAscentArc_negConjugate x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
  have hBN := dysonGlobalAscentArc_negConjugate x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
  simp only [hAN,hBN] at hMirror
  change IntervalIntegrable (fun r => B.negConj.velocity r*(dysonNegConjugateFunction H (B.negConj.path r)*
      nativeReflectedSimplePoleLogDefect A.negConj (B.negConj.path r))) volume c d ∧ _ at hMirror
  have hI₁ := intervalIntegrable_right_defect_of_mirror A B H hMirror.1
  have hI₂ : IntervalIntegrable (fun r => B.conjugate.velocity r*(H (B.conjugate.path r)*
      nativeRightReflectedSimplePoleLogDefect A (B.conjugate.path r))) volume c d := by
    apply intervalIntegrable_right_defect_of_mirror A B.conjugate H
    simpa only [DysonContourArc.negConj,DysonContourArc.conjugate,map_neg,Complex.conj_conj] using hMirror.2.1
  have hI₃ := intervalIntegrable_right_defect_of_mirror B A H hMirror.2.2.1
  have hI₄ : IntervalIntegrable (fun q => A.conjugate.velocity q*(H (A.conjugate.path q)*
      nativeRightReflectedSimplePoleLogDefect B (A.conjugate.path q))) volume a b := by
    apply intervalIntegrable_right_defect_of_mirror B A.conjugate H
    simpa only [DysonContourArc.negConj,DysonContourArc.conjugate,map_neg,Complex.conj_conj] using hMirror.2.2.2.1
  refine ⟨hI₁,hI₂,hI₃,hI₄,?_⟩
  have hPair := nativeReflectedBranchCorrectionPair_negConj_eq_conj_right A B H (dysonNegConjugateFunction H)
    (fun q _ => dysonNegConjugateFunction_neg_conj H (A.path q))
    (fun q _ => dysonNegConjugateFunction_neg_conj H (A.conjugate.path q))
    (fun q _ => dysonNegConjugateFunction_neg_conj H (B.path q))
    (fun q _ => dysonNegConjugateFunction_neg_conj H (B.conjugate.path q))
  have hEq := hMirror.2.2.2.2
  change nativeReflectedBranchCorrectionPair A.negConj B.negConj (dysonNegConjugateFunction H)=
    -nativeReflectedDividedDifferencePair A.negConj B.negConj (dysonNegConjugateFunction H)-
      nativeReflectedEndpointLogPair A.negConj B.negConj (dysonNegConjugateFunction H) at hEq
  rw [hPair,nativeReflectedDividedDifferencePair_negConj] at hEq
  have h := congrArg conj hEq
  simpa only [map_sub,map_neg,Complex.conj_conj,nativeRightReflectedEndpointLogPair] using h

end
end AggarwalHuang
