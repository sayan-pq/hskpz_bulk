import AggarwalHuang.DysonSmallAscentWindowSeparation
import AggarwalHuang.SmallShiftResidueCornerBudget

/-! # Source-only half-quantile window residue corners are logarithmically bounded -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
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


theorem dyson_halfPhase_window_residue_corner_bounds (hShift : |a-b|=(10000*P^10)⁻¹) :
    |curveLogDistanceRatio z₁ z₂| ≤ 19*Real.log P ∧
    ‖curveExponentialPrimitiveReflectionDifference ((10000*P^10)⁻¹/t) z₁ z₂‖ ≤ 1000*Real.log P := by
  obtain ⟨hLower,hUpper,hLowerStar,hUpperStar⟩ := dyson_small_ascent_window_distances x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hAbsA hAbsB
    z₁ z₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hShift.le
  rw [hShift] at hLower
  exact small_shift_residue_corner_bounds hP ht hT hInv hLower hUpper hLowerStar hUpperStar

end
end
end AggarwalHuang
