import AggarwalHuang.DysonStraightCoreEndpointLogRate

/-! # Every original color and reflection at a source-selected straight cross-core endpoint has a logarithmic mass -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_straight_cross_core_count_endpoint_log_mass_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) {c : ℝ}
    (hc₁ : u₁+4*dysonResidueRadialCutoff x u₁ v₁ P<c)
    (hc₂ : u₂+4*dysonResidueRadialCutoff x u₂ v₂ P<c)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂)
    (left e f : Bool) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    let zEnd := if left then S₂ (-r₂) else S₁ r₁
    let Q := fun z => I*dysonVerticalCountKernel x t E c z
    let J := fun q => dysonConjugateIf e (K.velocity q)*Q (dysonConjugateIf e (K.path q))*
      Complex.log (dysonConjugateIf e (K.path q)-dysonConjugateIf f zEnd)
    IntervalIntegrable J volume 0 1 ∧ (∫ q in (0:ℝ)..1,‖J q‖) ≤ 10000000*Real.log P ∧
      ‖∫ q in (0:ℝ)..1,J q‖ ≤ 10000000*Real.log P := by
  intro r₁ r₂ K zEnd Q J
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hRe : (S₁ r₁).re-(S₂ (-r₂)).re ≤ ‖S₁ r₁-S₂ (-r₂)‖ := by
    simpa only [Complex.sub_re] using Complex.re_le_norm (S₁ r₁-S₂ (-r₂))
  have hGap := hGeo.2.2.2.1
  change (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re at hGap
  have hLo₁ : r₁/5 ≤ ‖S₁ r₁-S₂ (-r₂)‖ := by linarith only [hGap,hRe,hr₂]
  have hLo₂ : r₂/5 ≤ ‖S₁ r₁-S₂ (-r₂)‖ := by linarith only [hGap,hRe,hr₁]
  rcases hE with hE|hE
  · subst E
    exact D₁.straight_core_count_endpoint_log_mass_le_commonCap k₁ hBand₁ hP hN hT hInv hc₁
      (S₂ (-r₂)) (S₁ r₁) (fun q hq => (hGeo.1 q hq).2.1) hLo₁ hGeo.2.1 left e f
  · subst E
    exact D₂.straight_core_count_endpoint_log_mass_le_commonCap k₂ hBand₂ hP hN hT hInv hc₂
      (S₂ (-r₂)) (S₁ r₁) (fun q hq => (hGeo.1 q hq).2.2) hLo₂ hGeo.2.2.1 left e f

end
end AggarwalHuang
