import AggarwalHuang.DysonResidueCoreDividedDifference
import AggarwalHuang.DysonNormalizedResidueExpansion
import AggarwalHuang.DysonSmallPhaseGaugeBound

/-! # True source data control both single-jump residue numerators -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 700000

theorem dyson_residue_singleJump_core_pointwise_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ P q₁ q₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hq₁ : 0 ≤ q₁) (hqP₁ : q₁ ≤ (P^2)⁻¹) (hq₂ : 0 ≤ q₂) (hqP₂ : q₂ ≤ (P^2)⁻¹)
    {z₁ z₂ V₁ V₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hPhase₂ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ))
    (hV₁ : ‖V₁‖ ≤ 2) (hV₂ : ‖V₂‖ ≤ 2) (GA GB : VerticalGraph) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₂ v₂
    let b := dysonGraphEdge t x u₁ v₁
    ‖V₁*V₂*dysonNormalizedResidueSingleJumpA x GA GB t a b z₁ z₂‖ ≤
      (576*‖dysonSaddleHessian x u₂ v₂‖*r₂)/‖z₁-z₂‖ ∧
    ‖V₁*V₂*dysonNormalizedResidueSingleJumpB x GA GB t b z₁ z₂‖ ≤
      (192*‖dysonSaddleHessian x u₁ v₁‖*r₁)/‖z₁-z₂‖ := by
  intro r₁ r₂ a b
  have hDD := dyson_residue_core_normalized_divided_differences x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hInv hShift hCenters hq₁ hqP₁ hq₂ hqP₂ hz₁ hz₂ hPhase₁ hPhase₂
  have hRatio := (dyson_small_phase_mixed_gauge_bound x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl k₂ hBand₂
    hP hN hT hInv hb ha (by simpa only [abs_sub_comm] using hShift)
    hq₂ hqP₂ hq₁ hqP₁ hz₂ hz₁ hPhase₂ hPhase₁).1
  have hA := norm_dysonNormalizedResidueSingleJumpA_le x GA GB t a b z₁ z₂ hDD.2.2.2 hRatio
  have hB := norm_dysonNormalizedResidueSingleJumpB_le x GA GB t b z₁ z₂ hDD.2.1
  have hVel : ‖V₁‖*‖V₂‖ ≤ 4 := by
    have h := mul_le_mul hV₁ hV₂ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    norm_num only at h
    exact h
  constructor
  · rw [norm_mul,norm_mul]
    have h := mul_le_mul hVel hA (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by ring)
  · rw [norm_mul,norm_mul]
    have h := mul_le_mul hVel hB (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by ring)

end
end AggarwalHuang
