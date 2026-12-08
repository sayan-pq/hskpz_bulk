import AggarwalHuang.DysonOrdinaryResidueCore
import AggarwalHuang.QuadraticPhasePairNull

/-! # The actual ordinary residue-residue core inherits the source logarithmic bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_ordinary_residue_core_integrable_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P cR cL : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|= (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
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
  intro r₁ r₂ T K
  let L := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      (dysonNormalizedResidueAnalyticProduct x GA GB t (dysonGraphEdge t x u₂ v₂)
          (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueSingleJumpA x GA GB t (dysonGraphEdge t x u₂ v₂)
          (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueSingleJumpB x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueDoubleJumpKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2))
  have hBound := dyson_normalized_ordinary_residue_core_integrable_log x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters GA GB hGA hGB S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  change IntegrableOn L T ((volume : Measure ℝ).prod volume) ∧ _ at hBound
  have hκ : 0 < ‖dysonSaddleHessian x u₂ v₂‖/2 := by
    have h := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
    linarith only [h]
  have hQuad : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        (((‖dysonSaddleHessian x u₂ v₂‖/2)*r^2:ℝ):ℂ) := by
    intro r
    rw [hPhase₂]
    congr 1
    push_cast
    ring
  have hNo := ae_pair_ne_of_quadratic_complex_phase S₁ S₂ hDiff₁.continuous.measurable
    hDiff₂.continuous.measurable _ _ hκ.ne' hQuad
  have hConst : (2*Real.pi*I:ℂ)^2*(t:ℂ)^2 ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')
  have hTMeas : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hAE : K=ᵐ[(((volume : Measure ℝ).prod volume).restrict T)] L := by
    filter_upwards [ae_restrict_of_ae hNo,ae_restrict_mem hTMeas] with r hNe hr
    have hX₁ : ∀ i,S₁ r.1 ≠ (x i:ℂ) := by
      intro i h
      have h' := congrArg Complex.im h
      simp only [Complex.ofReal_im] at h'
      exact (hUpper₁ r.1).ne' h'
    have hX₂ : ∀ i,S₂ r.2 ≠ (x i:ℂ) := by
      intro i h
      have h' := congrArg Complex.im h
      simp only [Complex.ofReal_im] at h'
      exact (hUpper₂ r.2).ne' h'
    have hExt := hExterior r hr
    have hAlg := dysonCovarianceResidueOuterKernel_eq_normalized_four_terms x GA GB t
      (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) cR cL (S₁ r.1) (S₂ r.2)
      hX₁ hX₂ hNe hExt.1 hExt.2.1 hExt.2.2.1 hExt.2.2.2
    dsimp only [K]
    rw [hAlg]
    dsimp only [L]
    rw [mul_comm ((2*Real.pi*I:ℂ)^2*(t:ℂ)^2), ← mul_assoc,
      mul_div_cancel_right₀ _ hConst]
  refine ⟨hBound.1.congr hAE.symm,?_⟩
  have hNorm : (fun r => ‖K r‖)=ᵐ[(((volume : Measure ℝ).prod volume).restrict T)]
      (fun r => ‖L r‖) := by
    filter_upwards [hAE] with r hr
    rw [hr]
  exact (integral_congr_ae hNorm).trans_le hBound.2

end
end AggarwalHuang
