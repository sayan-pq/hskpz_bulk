import AggarwalHuang.DysonMorseCoreFromCloseSaddles

/-! # The local four-cycle bound in the actual narrow half-quantile window -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem exists_dysonMorse_local_core_from_halfPhase_window {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) :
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
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hReference : dysonCriticalImaginaryPhase x ht (dysonGraphEdge t x u v)=
      Real.pi*((k:ℝ)+1/2) := by
    unfold dysonCriticalImaginaryPhase
    rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass]
    exact hHalf
  have hBand₁ := dysonCriticalImaginaryPhase_small_shift x ht hP1 hN hInv ha
  rw [hReference] at hBand₁
  unfold dysonCriticalImaginaryPhase at hBand₁
  rw [←hGraph₁,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁] at hBand₁
  have hBand : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
    rw [hGraph₁] at hBand₁
    linarith only [hBand₁]
  have hHeight : Real.sqrt t/4 ≤ v₁ :=
    (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k (by rw [hGraph₁];exact hBand)).le
  have hPoint := norm_sub_dysonBoundarySaddles_small_halfPhase_window x ht hv hMass k hHalf
    hP1 hN hInv hab ha hb
  dsimp only [stieltjesBoundaryObservationPath] at hPoint
  rw [←hGraph₁,←hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,
    stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂] at hPoint
  rw [hGraph₁,hGraph₂] at hPoint
  have hPoint' : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*|b-a| :=
    hPoint.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 8)) (abs_nonneg _))
  have hDistance := hPoint'.trans (tiny_shift_saddle_distance_le_height_div_12800 ht hP2 hInv hHeight hShift.le)
  have hHessian := norm_dysonSaddleHessian_sub_small_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb hShift.le
  exact exists_dysonMorse_local_core_from_close_saddles x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k hBand hP hN hT hDistance hHessian (by rw [abs_sub_comm];exact hShift.ge)

end
end AggarwalHuang
