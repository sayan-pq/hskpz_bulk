import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.DysonNormalizedResidueExpansion

/-! # The exact analytic divided-difference and jump pieces of one graph–residue factor -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

def dysonGraphResidueAnalyticPointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (w z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)*
  (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
  (verticalGraphCutValue G z₁-1)/((w-z₁)*(w-z₂))

def dysonGraphResidueJumpPointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (w z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)*
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
  (verticalGraphCutValue G z₁-verticalGraphCutValue G z₂)/((w-z₁)*(w-z₂)*(z₁-z₂))

theorem measurable_dysonGraphResidueAnalyticPointKernel {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => dysonGraphResidueAnalyticPointKernel x G t a b p.1 p.2.1 p.2.2) := by
  have hA := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hB := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hDD := measurable_gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b
  have hCut := measurable_verticalGraphCutValue G
  unfold dysonGraphResidueAnalyticPointKernel
  exact ((((hA.comp measurable_fst).div (hA.comp measurable_snd.snd)).mul
    ((hDD.comp (measurable_snd.fst.prodMk measurable_snd.snd)).div
      (hB.comp measurable_snd.fst))).mul
      ((hCut.comp measurable_snd.fst).sub measurable_const)).div
        ((measurable_fst.sub measurable_snd.fst).mul (measurable_fst.sub measurable_snd.snd))

theorem normalized_gaussian_graph_residue_point_eq_analytic_add_jump {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL : ℝ) (w z₁ z₂ : ℂ)
    (h₁₂ : z₁ ≠ z₂) (hw₁ : w ≠ z₁) (hw₂ : w ≠ z₂)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
       gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/((w-z₁)*(w-z₂)))*
      gaussianTwoPoleResidueDifference G (dysonStartingPolynomial x) t b cL z₁ z₂ =
      (2*Real.pi*I:ℂ)*(dysonGraphResidueAnalyticPointKernel x G t a b w z₁ z₂+
        dysonGraphResidueJumpPointKernel x G t a b w z₁ z₂) := by
  have hFb := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hFa := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  rw [gaussianTwoPoleResidueDifference_eq_analytic_and_jump G (dysonStartingPolynomial x) t b cL z₁ z₂
    h₁₂ (by simp only [hL₁,hL₂])]
  simp only [if_pos hL₁]
  unfold dysonGraphResidueAnalyticPointKernel dysonGraphResidueJumpPointKernel
  field_simp [hFb,hFa,sub_ne_zero.mpr hw₁,sub_ne_zero.mpr hw₂,sub_ne_zero.mpr h₁₂]

theorem norm_dysonGraphResidueAnalyticPointKernel_le {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) (w z₁ z₂ : ℂ) {A B : ℝ}
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B) :
    ‖dysonGraphResidueAnalyticPointKernel x G t a b w z₁ z₂‖ ≤
      A*B*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹) := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  unfold dysonGraphResidueAnalyticPointKernel
  rw [norm_div,norm_mul,norm_mul,norm_mul]
  have h := mul_le_mul (mul_le_mul hA hB (norm_nonneg _) hAN)
    (norm_verticalGraphCutValue_sub_one_le_one G z₁) (norm_nonneg _) (mul_nonneg hAN hBN)
  have h' := div_le_div_of_nonneg_right h (mul_nonneg (norm_nonneg (w-z₁)) (norm_nonneg (w-z₂)))
  exact h'.trans_eq (by simp only [div_eq_mul_inv,mul_inv,mul_one])

end
end AggarwalHuang
