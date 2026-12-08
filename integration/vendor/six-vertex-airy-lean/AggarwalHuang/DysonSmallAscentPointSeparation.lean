import AggarwalHuang.DysonEqualAscentPointSeparation
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.DysonSmallPhaseAscentDisplacement

/-! # Genuine equal small-phase points have polynomial separation on every pair of ascent arms -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 900000

theorem tiny_shift_center_bound_le_inverse_cap_sq {P δ D : ℝ} (hP : 1 ≤ P)
    (hShift : δ ≤ (10000*P^10)⁻¹) (hD : D ≤ 8*P*δ) : D ≤ 1/(8*P^2) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPow : P^2 ≤ P^9 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P^7) (sq_nonneg P)
    convert h using 1 <;> ring
  calc
    D ≤ 8*P*δ := hD
    _ ≤ 8*P*(10000*P^10)⁻¹ := mul_le_mul_of_nonneg_left hShift (by positivity)
    _ = 1/(1250*P^9) := by field_simp;norm_num
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by nlinarith only [hPow,sq_nonneg P])

theorem dyson_small_ascent_points_distance_lower_of_center_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hab : a ≤ b) (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 8*P*|a-b|)
    (z₁ z₂ : ℂ) (hUpper₁ : 0 < z₁.im) (hUpper₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    |a-b|/(128*P^5) ≤ ‖z₁-z₂‖ ∧ ‖z₁-z₂‖ ≤ 6*P ∧
      (4*P)⁻¹ ≤ ‖z₁-star z₂‖ ∧ ‖z₁-star z₂‖ ≤ 6*P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hB₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4 := by rw [hGraph₁];exact hBand₁
  have hB₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4 := by rw [hGraph₂];exact hBand₂
  obtain ⟨hBall₁,-⟩ := dyson_small_ascent_phase_mem_and_real_displacement x ht hv₁ hMass₁ k₁ hB₁ hP hInv
    hUpper₁ (by rw [hGraph₁];exact hPhase₁)
  obtain ⟨hBall₂,hDisp⟩ := dyson_small_ascent_phase_mem_and_real_displacement x ht hv₂ hMass₂ k₂ hB₂ hP hInv
    hUpper₂ (by rw [hGraph₂];exact hPhase₂)
  obtain ⟨hNorm₁,hIm₁⟩ := dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ hGraph₁ k₁
    (hBand₁.trans (by norm_num)) hP1 hN hT hInv ha hBall₁
  obtain ⟨hNorm₂,hIm₂⟩ := dyson_band_morse_source_point_commonCap_bounds x ht hv₂ hMass₂ hGraph₂ k₂
    (hBand₂.trans (by norm_num)) hP1 hN hT hInv hb hBall₂
  have hDisp' : 1/(4*P^2) ≤ |z₂.re-u₂| := by
    have he : (P^2)⁻¹/4=1/(4*P^2) := by field_simp
    simpa only [he] using hDisp
  have hDistance := dyson_equal_ascent_points_distance_lower x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hab hP1 hN hT hInv ha z₁ z₂ hPhase₁ hPhase₂ hNorm₁ hNorm₂ hIm₁ hIm₂ hDisp'
    (tiny_shift_center_bound_le_inverse_cap_sq hP1 hShift hCenters)
  have hDistUpper := (norm_sub_le z₁ z₂).trans (add_le_add hNorm₁ hNorm₂)
  have hCrossUpper := (norm_sub_le z₁ (star z₂)).trans (add_le_add hNorm₁ (by simpa only [norm_star] using hNorm₂))
  have hCrossIm := Complex.im_le_norm (z₁-star z₂)
  have hStarIm : (star z₂).im= -z₂.im := by rw [Complex.star_def,Complex.conj_im]
  rw [Complex.sub_im,hStarIm,sub_neg_eq_add] at hCrossIm
  have hFrac : (4*P)⁻¹=2*(8*P)⁻¹ := by field_simp;ring
  refine ⟨hDistance,by linarith only [hDistUpper],?_,by linarith only [hCrossUpper]⟩
  rw [hFrac]
  linarith only [hCrossIm,hIm₁,hIm₂]

end
end AggarwalHuang
