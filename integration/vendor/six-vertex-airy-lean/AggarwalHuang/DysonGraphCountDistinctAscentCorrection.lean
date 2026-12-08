import AggarwalHuang.DysonDistinctAscentReflectedCorrection
import AggarwalHuang.DysonGraphCountDistinctAscentReciprocity
import AggarwalHuang.DysonGraphCountCauchyReciprocity

/-! # Actual graph-count correction integrals for two distinct-observation ascents

Only avoidance of the fixed descent graph remains as geometric input.
Crossings between the two ascent arcs, all finite Cauchy integrability,
and principal-log endpoint integrability are discharged internally.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_graph_count_distinct_ascent_reflected_correction_integrable_and_eq
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (E : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hGW : ∀ q ∈ Icc a b,
      (G.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re ≠
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hGZ : ∀ q ∈ Icc c d,
      (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).im).re ≠
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).re) :
    let H := dysonGraphCountIntegrand x t E G
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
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
  intro H A B
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hBU (q : ℝ) (hq : q ∈ Icc c d) : 0 < (B.path q).im := by
    have hq0 := hc.trans_le hq.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hq0]
      using hZUpper ⟨q,hq0⟩
  have hAC := continuousOn_graphCount_on_upper_arc_and_conjugate x ht E G hBound hVel hM hReflection A hAU hGW
  have hBC := continuousOn_graphCount_on_upper_arc_and_conjugate x ht E G hBound hVel hM hReflection B hBU hGZ
  exact dyson_distinct_ascent_native_reflected_correction_integrable_and_eq x ht hv₁ hv₂ hMass₁ hMass₂ hObs
    W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd H
    (measurable_dysonGraphCountIntegrand x t E G) hAC.1 hBC.1 hAC.2 hBC.2

end
end AggarwalHuang
