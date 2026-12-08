import AggarwalHuang.DysonEqualAscentPhaseGap

/-! # Polynomial separation of equal-phase ascent points without an arm-orientation assumption -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 900000

theorem dyson_equal_ascent_points_distance_lower {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b q P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hab : a ≤ b) (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (z₁ z₂ : ℂ)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q:ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ))
    (hz₁ : ‖z₁‖ ≤ 3*P) (hz₂ : ‖z₂‖ ≤ 3*P)
    (hIm₁ : (8*P)⁻¹ ≤ z₁.im) (hIm₂ : (8*P)⁻¹ ≤ z₂.im)
    (hDisp : 1/(4*P^2) ≤ |z₂.re-u₂|)
    (hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 1/(8*P^2)) :
    |a-b|/(128*P^5) ≤ ‖z₁-z₂‖ := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hSlope : 0 ≤ (b-a)/t := div_nonneg (sub_nonneg.mpr hab) ht.le
  have hGap := dyson_equal_ascent_phase_real_gap x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hab z₁ z₂ hPhase₁ hPhase₂
  have hPhase := norm_finiteDysonPhase_sub_le_on_upper_ball x ht
    (by positivity : 0 < (8*P)⁻¹) (ha.trans (by linarith only [hP0] : P ≤ 3*P)) hz₁ hz₂ hIm₁ hIm₂
  have hC : 2*(3*P)/t+((m+1:ℕ):ℝ)/(8*P)⁻¹ ≤ 16*P^2 := by
    have hTime := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 6*P)
    have hCount := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 8*P)
    simp only [div_eq_mul_inv,inv_inv,Nat.cast_add,Nat.cast_one]
    dsimp only [criticalCount] at hCount
    nlinarith only [hTime,hCount]
  have hBound := hPhase.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg (z₁-z₂)))
  have hReal := Complex.abs_re_le_norm (finiteDysonPhase t a x z₁-finiteDysonPhase t a x z₂)
  simp only [Complex.sub_re] at hReal
  have hDispMul := mul_le_mul_of_nonneg_left hDisp hSlope
  have hCenterMul := mul_le_mul_of_nonneg_left hCenters hSlope
  have hHalf : 1/(4*P^2)=2*(1/(8*P^2)) := by field_simp;ring
  rw [hHalf] at hDispMul
  have hBasic : ((b-a)/t)*(1/(8*P^2)) ≤ 16*P^2*‖z₁-z₂‖ := by
    nlinarith only [hGap,hBound,hReal,hDispMul,hCenterMul]
  have hFrac : ((b-a)/t)*(1/(8*P^2))=(b-a)/(8*t*P^2) := by field_simp
  rw [hFrac] at hBasic
  have hTimes := (div_le_iff₀ (by positivity : 0 < 8*t*P^2)).mp hBasic
  have hTScale := mul_le_mul_of_nonneg_right hT
    (by positivity : 0 ≤ 128*P^4*‖z₁-z₂‖)
  rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab)]
  apply (div_le_iff₀ (by positivity : 0 < 128*P^5)).mpr
  nlinarith only [hTimes,hTScale]

end
end AggarwalHuang
