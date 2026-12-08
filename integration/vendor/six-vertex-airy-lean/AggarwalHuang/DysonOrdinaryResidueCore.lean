import AggarwalHuang.DysonResidueAnalyticCore
import AggarwalHuang.DysonResidueSingleJumpBCore
import AggarwalHuang.DysonResidueDoubleJumpRectangle
import AggarwalHuang.FourKernelIntegralBound

/-! # All four ordinary normalized residue core components are logarithmically integrable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_normalized_ordinary_residue_core_integrable_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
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
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let T := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      (dysonNormalizedResidueAnalyticProduct x GA GB t (dysonGraphEdge t x u₂ v₂)
          (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueSingleJumpA x GA GB t (dysonGraphEdge t x u₂ v₂)
          (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueSingleJumpB x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)+
        dysonNormalizedResidueDoubleJumpKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2))
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ r in T,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1000000000*Real.log P := by
  intro r₁ r₂ T K
  let K₁ := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
    dysonNormalizedResidueAnalyticProduct x GA GB t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)
  let K₂ := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
    dysonNormalizedResidueSingleJumpA x GA GB t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)
  let K₃ := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
    dysonNormalizedResidueSingleJumpB x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)
  let K₄ := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
    dysonNormalizedResidueDoubleJumpKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)
  have h₁ := dyson_residue_analytic_core_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift.le hCenters (Or.inr ⟨rfl,rfl⟩) GA GB S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  have h₂ := dyson_residue_singleJumpA_core_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift.le hCenters GA GB hGB S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  have h₃ := dyson_residue_singleJumpB_core_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift.le hCenters GA GB hGA S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  have h₄ := dyson_residue_doubleJump_rectangle_integrable_log x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift (Or.inl rfl) GB GA hGB hGA S₁ S₂
    hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  have hSwap : (fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonNormalizedResidueDoubleJumpKernel x GB GA t (dysonGraphEdge t x u₁ v₁)
        (S₁ r.1) (S₂ r.2))=K₄ := by
    funext r
    dsimp only [K₄,dysonNormalizedResidueDoubleJumpKernel]
    ring
  rw [hSwap] at h₄
  have hK : K=fun r => K₁ r+K₂ r+K₃ r+K₄ r := by
    funext r
    dsimp only [K,K₁,K₂,K₃,K₄]
    ring
  have hSum := integrable_four_sum_integral_norm_le
    (((volume : Measure ℝ).prod volume).restrict T) (f₁:=K₁) (f₂:=K₂) (f₃:=K₃) (f₄:=K₄)
    h₁.1 h₂.1 h₃.1 h₄.1 h₁.2 h₂.2 h₃.2 h₄.2
  have hPoint (r : ℝ × ℝ) : K₁ r+K₂ r+K₃ r+K₄ r=K r := congrFun hK.symm r
  simp_rw [hPoint] at hSum
  refine ⟨hSum.1,hSum.2.trans ?_⟩
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hEp0 : 0 ≤ (P^2)⁻¹ := by positivity
  have hEp1 : (P^2)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP2,sq_nonneg (P-2)]
  have hEpSq : ((P^2)⁻¹)^2 ≤ 1 := by nlinarith only [hEp0,hEp1,sq_nonneg ((P^2)⁻¹-1)]
  have hLogHalf : (1/2:ℝ) ≤ Real.log P := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have h' := Real.log_le_log (by norm_num : (0:ℝ)<2) hP2
    norm_num at h
    linarith only [h,h']
  nlinarith only [hEp0,hEp1,hEpSq,hLogHalf]

end
end AggarwalHuang
