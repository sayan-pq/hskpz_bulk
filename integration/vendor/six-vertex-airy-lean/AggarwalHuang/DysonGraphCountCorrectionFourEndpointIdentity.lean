import AggarwalHuang.DysonGraphCountDistinctAscentCorrection
import AggarwalHuang.DysonLeftGraphCountFourEndpointPolarization

/-! # Exact finite full-reflection correction identity with core and remote connectors -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

def nativeReflectedEndpointLogPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  (nativeEndpointLogPair U V H+nativeEndpointLogPair V U H)-
    (nativeEndpointLogPair U V.conjugate H+nativeEndpointLogPair V.conjugate U H)-
    (nativeEndpointLogPair U.conjugate V H+nativeEndpointLogPair V U.conjugate H)+
    (nativeEndpointLogPair U.conjugate V.conjugate H+nativeEndpointLogPair V.conjugate U.conjugate H)

theorem dyson_graph_count_distinct_ascent_correction_four_endpoint_identity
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
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y)) :
    let H := dysonGraphCountIntegrand x t E G
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    ∀ {j k l u : ℝ}, j ≤ k → l ≤ u →
      ∀ (C0 : DysonContourArc j k) (T : DysonContourArc l u),
      (∀ z ∈ (A.path '' Icc a b ∪ B.path '' Icc c d) ∪
        (C0.path '' Icc j k ∪ T.path '' Icc l u),
        0 < z.im ∧ z.re < (G.path z.im).re) →
      C0.path j=A.path a → C0.path k=B.path c →
      T.path l=A.path b → T.path u=B.path d →
      2*nativeReflectedBranchCorrectionPair A B H=
        -nativeReflectedDividedDifferencePair A A H-nativeReflectedDividedDifferencePair B B H+
          nativeReflectedDividedDifferencePair C0 C0 H+nativeReflectedDividedDifferencePair T T H-
          2*nativeReflectedDividedDifferencePair C0 T H-2*nativeReflectedEndpointLogPair A B H := by
  intro H A B j k l u hjk hlu C0 T hMeta hCS hCE hTS hTE
  have hGW : ∀ q ∈ Icc a b,
      (G.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re ≠
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re := by
    intro q hq
    exact ne_of_gt (hMeta (A.path q) (Or.inl (Or.inl (mem_image_of_mem _ hq)))).2
  have hGZ : ∀ q ∈ Icc c d,
      (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).im).re ≠
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).re := by
    intro q hq
    exact ne_of_gt (hMeta (B.path q) (Or.inl (Or.inr (mem_image_of_mem _ hq)))).2
  have hData := dyson_graph_count_distinct_ascent_reflected_correction_integrable_and_eq
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    E G hBound hVel hM hReflection hGW hGZ
  have hCorrection := hData.2.2.2.2
  change nativeReflectedBranchCorrectionPair A B H=
    -nativeReflectedDividedDifferencePair A B H-nativeReflectedEndpointLogPair A B H at hCorrection
  have hPolar := dyson_left_graph_count_four_endpoint_polarization x ht E G hBound hVel hM hReflection
    hab hcd hjk hlu A B C0 T hMeta hCS hCE hTS hTE
  linear_combination 2*hCorrection-hPolar

end
end AggarwalHuang
