import AggarwalHuang.DysonSmallAscentPointSeparation
import AggarwalHuang.DysonHalfPhaseWindowSaddleData

/-! # Source-only residue endpoint distances at the actual half-quantile window -/
namespace AggarwalHuang
open Complex Set
noncomputable section

section
variable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : a ≤ b) (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) (hAbsA : |a| ≤ P) (hAbsB : |b| ≤ P)
    (z₁ z₂ : ℂ) (hUpper₁ : 0 < z₁.im) (hUpper₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ))
include ht hv hMass hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hAbsA hAbsB
  hUpper₁ hUpper₂ hPhase₁ hPhase₂

theorem dyson_small_ascent_window_distances (hShift : |a-b| ≤ (10000*P^10)⁻¹) :
    |a-b|/(128*P^5) ≤ ‖z₁-z₂‖ ∧ ‖z₁-z₂‖ ≤ 6*P ∧
      (4*P)⁻¹ ≤ ‖z₁-star z₂‖ ∧ ‖z₁-star z₂‖ ≤ 6*P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hBand₁,hBand₂,hCenters⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
  exact dyson_small_ascent_points_distance_lower_of_center_bound x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k k hBand₁ hBand₂ hab hP hN hT hInv hAbsA hAbsB hShift hCenters z₁ z₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂

theorem dyson_small_ascent_window_distances_fixed_shift (hShift : |a-b|=(10000*P^10)⁻¹) :
    (1280000*P^15)⁻¹ ≤ ‖z₁-z₂‖ ∧ ‖z₁-z₂‖ ≤ 6*P ∧
      (4*P)⁻¹ ≤ ‖z₁-star z₂‖ ∧ ‖z₁-star z₂‖ ≤ 6*P := by
  obtain ⟨hD,hU,hC,hCU⟩ := dyson_small_ascent_window_distances x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hAbsA hAbsB
    z₁ z₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hShift.le
  have he : |a-b|/(128*P^5)=(1280000*P^15)⁻¹ := by rw [hShift];field_simp;ring
  rw [he] at hD
  exact ⟨hD,hU,hC,hCU⟩

end
end
end AggarwalHuang
