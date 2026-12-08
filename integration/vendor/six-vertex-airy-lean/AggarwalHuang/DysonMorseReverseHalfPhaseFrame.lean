import AggarwalHuang.DysonMorseCoreFromCloseSaddles
import AggarwalHuang.DysonHalfPhaseWindowSaddleData

/-! # The reverse compatible Morse frame in the actual half-quantile window -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem exists_dysonMorse_reverse_local_core_from_halfPhase_window {m : ℕ} (x : Fin (m+1) → ℝ)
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
    let ρ := v₂/12800
    let κ := ‖dysonSaddleHessian x u₂ v₂‖
    ∃ G₁ G₂ : OpenPartialHomeomorph ℂ ℂ,∃ d e : ℂ,
      (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂ ∧
      (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁ ∧
      G₁.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) ∧
      G₂.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
      Metric.closedBall 0 (v₂/1600) ⊆ G₁.target ∧
      Metric.closedBall 0 (v₁/1600) ⊆ G₂.target ∧
      ‖d‖=1 ∧ ‖e-d‖ ≤ (1/7:ℝ) ∧ ‖e‖ ≤ (8/7:ℝ) ∧
      dysonSaddleHessian x u₂ v₂*d^2= -(κ:ℂ) ∧
      dysonSaddleHessian x u₁ v₁*e^2= -(κ:ℂ) ∧
      100*(P^2)⁻¹ ≤ κ*ρ^2/2 ∧
      let K := fun p => dysonMorseFourPhaseWeight x t b a G₁ G₂ d e p*
        dysonMorseFourPoleKernel G₁ G₂ d e p
      IntegrableOn K (fourPoleRealBox ρ) fourPoleRealVolume ∧
        (∫ p in fourPoleRealBox ρ,‖K p‖ ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  obtain ⟨hBand₁,hBand₂,hCenters⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass
    k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
  have hBand₂' : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := hBand₂.trans (by norm_num)
  have hHeight₂ : Real.sqrt t/4 ≤ v₂ :=
    (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₂ hMass₂ k
      (by rw [hGraph₂];exact hBand₂')).le
  have hShift' : |a-b| ≤ (10000*P^10)⁻¹ := by rw [abs_sub_comm];exact hShift.le
  have hDistance : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ v₂/12800 :=
    hCenters.trans (tiny_shift_saddle_distance_le_height_div_12800 ht hP2 hInv hHeight₂ hShift')
  have hHessian := norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₂ hv₁ hMass₂ hMass₁
    (show ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ v₂/72 by
      linarith only [hDistance,hv₂])
  exact exists_dysonMorse_local_core_from_close_saddles x ht hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁
    k hBand₂' hP hN hT hDistance hHessian hShift.ge

end
end AggarwalHuang
