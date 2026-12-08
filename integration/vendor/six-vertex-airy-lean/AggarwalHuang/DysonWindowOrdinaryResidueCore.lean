import AggarwalHuang.DysonOrdinaryResidueCoreActual
import AggarwalHuang.DysonHalfPhaseWindowSaddleData

/-! # The actual half-quantile window gives the ordinary residue core logarithmic rate -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_halfPhase_window_ordinary_residue_core_integrable_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ P cR cL : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|= (10000*P^10)⁻¹)
    (GA GB : VerticalGraph)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hExterior : ∀ r ∈ Icc (-dysonResidueRadialCutoff x u₁ v₁ P) (dysonResidueRadialCutoff x u₁ v₁ P) ×ˢ
      Icc (-dysonResidueRadialCutoff x u₂ v₂ P) (dysonResidueRadialCutoff x u₂ v₂ P),
      (S₁ r.1).re < cR ∧ (S₂ r.2).re < cR ∧ cL < (S₁ r.1).re ∧ cL < (S₂ r.2).re) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let T := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonCovarianceResidueOuterKernel x GA GB t (dysonGraphEdge t x u₂ v₂)
        (dysonGraphEdge t x u₁ v₁) cR cL (S₁ r.1) (S₂ r.2)/((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ r in T,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1000000000*Real.log P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hData :
      |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
        Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
        Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
        8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| := by
    rcases le_total (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) with hOrder|hOrder
    · obtain ⟨hB₁,hB₂,hC⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1 hN hInv hOrder hWindow₁ hWindow₂
      exact ⟨hB₁,hB₂,by simpa only [norm_sub_rev] using hC⟩
    · obtain ⟨hB₂,hB₁,hC⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
      exact ⟨hB₁,hB₂,by simpa only [abs_sub_comm] using hC⟩
  obtain ⟨hBand₁,hBand₂,hCenters⟩ := hData
  exact dyson_ordinary_residue_core_integrable_log x ht hv₁ hv₂ hMass₁ hMass₂ k k
    hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters GA GB hGA hGB S₁ S₂ hDiff₁ hDiff₂
    hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hExterior

end
end AggarwalHuang
