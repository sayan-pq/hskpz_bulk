import AggarwalHuang.DysonSmallAscentPointSeparation
import AggarwalHuang.SmallShiftResidueCornerBudget

/-! # Actual equal-phase ascent points have logarithmic residue corners -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem dyson_small_ascent_residue_corner_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hab : a ≤ b) (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| = (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 8*P*|a-b|)
    (z₁ z₂ : ℂ) (hUpper₁ : 0 < z₁.im) (hUpper₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    |curveLogDistanceRatio z₁ z₂| ≤ 19*Real.log P ∧
    ‖curveExponentialPrimitiveReflectionDifference ((10000*P^10)⁻¹/t) z₁ z₂‖ ≤ 1000*Real.log P := by
  obtain ⟨hLower,hUpper,hLowerStar,hUpperStar⟩ :=
    dyson_small_ascent_points_distance_lower_of_center_bound x ht hv₁ hv₂ hMass₁ hMass₂
      hGraph₁ hGraph₂ k₁ k₂ hBand₁ hBand₂ hab hP hN hT hInv ha hb hShift.le hCenters
      z₁ z₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
  rw [hShift] at hLower
  exact small_shift_residue_corner_bounds hP ht hT hInv hLower hUpper hLowerStar hUpperStar

end
end AggarwalHuang
