import AggarwalHuang.DysonResidueDoubleJumpCore
import AggarwalHuang.DysonResidueSingleJumpCore

/-! # The double-jump logarithmic bound on the full radial core rectangle -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_residue_doubleJump_rectangle_integrable_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P E : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hAnchor : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂)
    (GA GB : VerticalGraph)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let T := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E (S₁ r.1) (S₂ r.2)
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ r in T,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 202752*Real.log P := by
  intro r₁ r₂ T K
  let R := dysonDoubleJumpCoreRegion x GA GB S₁ S₂ u₁ v₁ u₂ v₂ P
  let U := T ∩ R
  have hP0 : 0 < P := by linarith only [hP]
  have hTMeas : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hR : MeasurableSet R := measurableSet_dysonDoubleJumpCoreRegion x GA GB S₁ S₂
    hDiff₁.continuous.measurable hDiff₂.continuous.measurable u₁ v₁ u₂ v₂ P
  have hU : MeasurableSet U := hTMeas.inter hR
  obtain ⟨hIR,hBR⟩ := dyson_residue_doubleJump_core_integrable_log x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift hAnchor GA GB hGA hGB S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  change IntegrableOn K R ((volume : Measure ℝ).prod volume) at hIR
  have hIU := hIR.mono_set (show U ⊆ R from fun p hp => hp.2)
  have hBU := setIntegral_mono_set hIR.norm (Filter.Eventually.of_forall fun p => norm_nonneg (K p))
    (Filter.Eventually.of_forall (show U ⊆ R from fun p hp => hp.2))
  have hZero (p : ℝ × ℝ) (hp : p ∈ T) (hpU : p ∉ U) : K p=0 := by
    have hC₁ := dyson_radial_phase_le_of_mem_cutoff x u₁ hv₁ hP0 hp.1
    have hC₂ := dyson_radial_phase_le_of_mem_cutoff x u₂ hv₂ hP0 hp.2
    by_cases hJ₁ : verticalGraphCutValue GA (S₁ p.1)-verticalGraphCutValue GA (S₂ p.2)=0
    · simp only [K,dysonNormalizedResidueDoubleJumpKernel,hJ₁,mul_zero,zero_mul,zero_div]
    · have hJ₂ : verticalGraphCutValue GB (S₁ p.1)-verticalGraphCutValue GB (S₂ p.2)=0 := by
        by_contra h
        exact hpU ⟨hp,⟨hC₁,hC₂⟩,hJ₁,h⟩
      simp only [K,dysonNormalizedResidueDoubleJumpKernel,hJ₂,mul_zero,zero_div]
  obtain ⟨hIT,hEq⟩ := integrableOn_and_integral_norm_eq_of_zero_off_subset
    ((volume : Measure ℝ).prod volume) hU hTMeas (fun p hp => hp.1) K hIU hZero
  exact ⟨hIT,hEq.trans_le (hBU.trans hBR)⟩

end
end AggarwalHuang
