import AggarwalHuang.DysonBandSaddleSensitivity

/-! # The actual half-quantile observation window supplies both saddle bands and their distance -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem dyson_halfPhase_window_saddle_bands_and_distance {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P) (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) :
    |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 8*P*|a-b| := by
  have hRef : dysonCriticalImaginaryPhase x ht (dysonGraphEdge t x u v)=
      Real.pi*((k:ℝ)+1/2) := by
    unfold dysonCriticalImaginaryPhase
    rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass]
    exact hHalf
  have hBand₁ := dysonCriticalImaginaryPhase_small_shift x ht hP hN hInv ha
  have hBand₂ := dysonCriticalImaginaryPhase_small_shift x ht hP hN hInv hb
  rw [hRef] at hBand₁ hBand₂
  unfold dysonCriticalImaginaryPhase at hBand₁ hBand₂
  rw [←hGraph₁,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,hGraph₁] at hBand₁
  rw [←hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂,hGraph₂] at hBand₂
  have hPoint := norm_sub_dysonBoundarySaddles_small_halfPhase_window x ht hv hMass k hHalf
    hP hN hInv hab ha hb
  dsimp only [stieltjesBoundaryObservationPath] at hPoint
  rw [←hGraph₁,←hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,
    stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂,hGraph₁,hGraph₂] at hPoint
  have hPoint' : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*|b-a| :=
    hPoint.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 8)) (abs_nonneg _))
  exact ⟨hBand₁,hBand₂,by simpa only [norm_sub_rev,abs_sub_comm b a] using hPoint'⟩

end
end AggarwalHuang
