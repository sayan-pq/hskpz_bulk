import AggarwalHuang.DysonMorseCorePolynomialBudget
import AggarwalHuang.DysonMorseCoreLogIntegral
import AggarwalHuang.DysonGeneralSaddleDirections

/-! # Constructing the full local contour estimate from two actual saddles -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem exists_dysonMorse_local_core_from_close_saddles {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k : ℕ) (hBand : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hDistance : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/12800)
    (hHessian : ‖dysonSaddleHessian x u₂ v₂-dysonSaddleHessian x u₁ v₁‖ ≤
      ‖dysonSaddleHessian x u₁ v₁‖/8)
    (hSep : (10000*P^10)⁻¹ ≤ |a-b|) :
    let ρ := v₁/12800
    let κ := ‖dysonSaddleHessian x u₁ v₁‖
    ∃ G₁ G₂ : OpenPartialHomeomorph ℂ ℂ,∃ d e : ℂ,
      (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁ ∧
      (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂ ∧
      G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
      G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) ∧
      Metric.closedBall 0 (v₁/1600) ⊆ G₁.target ∧
      Metric.closedBall 0 (v₂/1600) ⊆ G₂.target ∧
      ‖d‖=1 ∧ ‖e-d‖ ≤ (1/7:ℝ) ∧ ‖e‖ ≤ (8/7:ℝ) ∧
      dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ) ∧
      dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ) ∧
      100*(P^2)⁻¹ ≤ κ*ρ^2/2 ∧
      let K := fun p => dysonMorseFourPhaseWeight x t a b G₁ G₂ d e p*
        dysonMorseFourPoleKernel G₁ G₂ d e p
      IntegrableOn K (fourPoleRealBox ρ) fourPoleRealVolume ∧
        (∫ p in fourPoleRealBox ρ,‖K p‖ ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  intro ρ κ
  have hP0 : 0 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hH₁ : dysonSaddleHessian x u₁ v₁ ≠ 0 := norm_pos_iff.mp
    ((dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _))
  have hH₂ : dysonSaddleHessian x u₂ v₂ ≠ 0 := norm_pos_iff.mp
    ((dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _))
  obtain ⟨G₁,hG₁,hSrc₁,hTarget₁,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨G₂,hG₂,hSrc₂,hTarget₂,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₂ hMass₂
  obtain ⟨d,-,hd,-,hD,-,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u₁ v₁)
  let e := d*halfLogRoot (dysonSaddleHessian x u₁ v₁/dysonSaddleHessian x u₂ v₂)
  obtain ⟨hE,hNear,he⟩ := nearby_quadratic_direction_properties hH₁ hH₂ hHessian hd hD
  have hρ : 0 < ρ := by dsimp only [ρ];positivity
  have hρ₁ : ρ ≤ v₁/6400 := by dsimp only [ρ];linarith only [hv₁]
  have hρ₂ : ρ ≤ v₂/6400 := by
    have hV := half_height_le_of_close_spectral_points hv₁ hDistance
    dsimp only [ρ]
    linarith only [hV]
  have hOuter : 6*ρ ≤ 4*P := by
    have hV := dysonSaddle_height_le_commonCap x ht hv₁ hMass₁ hP0 hN hT
    dsimp only [ρ]
    linarith only [hV,hP0]
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
      (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by rw [hGraph₁];exact hBand
  have hBudget : 100*(P^2)⁻¹ ≤ κ*ρ^2/2 := morse_core_phase_budget hP
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k hBand')
  refine ⟨G₁,G₂,d,e,hG₁,hG₂,hSrc₁,hSrc₂,hTarget₁,hTarget₂,hd,hNear,he,hD,hE,hBudget,?_⟩
  exact dysonMorse_fourPole_phase_core_integrable_integral_le_log x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hDistance
    (norm_nonneg _) hP2 hGraph₁ hGraph₂ hSep hOuter hD hE

end
end AggarwalHuang
