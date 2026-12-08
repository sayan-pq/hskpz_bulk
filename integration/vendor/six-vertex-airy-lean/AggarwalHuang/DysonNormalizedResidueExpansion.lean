import AggarwalHuang.DysonResidueJumpDecomposition

/-! # Normalized analytic and single-jump residue terms -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 600000

theorem measurable_gaussianAnalyticDividedDifference (p : Polynomial ℂ) (t E : ℝ) :
    Measurable (fun z : ℂ × ℂ => gaussianAnalyticDividedDifference p t E z.1 z.2) := by
  let F := gaussianInverseHeatIntegrand p t E
  have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand p t E).continuous.measurable
  have hD : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv p t E).measurable
  have hEq : MeasurableSet {z : ℂ × ℂ | z.1=z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hMeas : Measurable (fun z : ℂ × ℂ => if z.1=z.2 then deriv F z.2 else
      (F z.1-F z.2)/(z.1-z.2)) := Measurable.ite hEq (hD.comp measurable_snd)
        (((hF.comp measurable_fst).sub (hF.comp measurable_snd)).div (measurable_fst.sub measurable_snd))
  convert hMeas using 1
  funext z
  by_cases h : z.1=z.2
  · simp only [h,gaussianAnalyticDividedDifference,dslope_same,F,ite_true]
  · rw [if_neg h,gaussianAnalyticDividedDifference_of_ne p t E h]

theorem norm_verticalGraphCutValue_le_one (G : VerticalGraph) (z : ℂ) : ‖verticalGraphCutValue G z‖ ≤ 1 := by
  by_cases h : (G.path z.im).re < z.re <;> simp [verticalGraphCutValue,h]

theorem norm_verticalGraphCutValue_sub_one_le_one (G : VerticalGraph) (z : ℂ) :
    ‖verticalGraphCutValue G z-1‖ ≤ 1 := by
  by_cases h : (G.path z.im).re < z.re <;> simp [verticalGraphCutValue,h]

def dysonNormalizedResidueAnalyticProduct {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a z₁ z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)*
  (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
  verticalGraphCutValue GA z₁*(verticalGraphCutValue GB z₁-1)

def dysonNormalizedResidueSingleJumpA {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a z₁ z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)*
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
  verticalGraphCutValue GA z₁*(verticalGraphCutValue GB z₁-verticalGraphCutValue GB z₂)/(z₁-z₂)

def dysonNormalizedResidueSingleJumpB {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t b : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
  (verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂)*
  (verticalGraphCutValue GB z₁-1)/(z₁-z₂)

theorem dysonCovarianceResidueOuterKernel_eq_normalized_four_terms {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) (h₁₂ : z₁ ≠ z₂)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z₁ z₂ =
      (2*Real.pi*I:ℂ)^2*(t:ℂ)^2*
        (dysonNormalizedResidueAnalyticProduct x GA GB t a b z₁ z₂+
          dysonNormalizedResidueSingleJumpA x GA GB t a b z₁ z₂+
          dysonNormalizedResidueSingleJumpB x GA GB t b z₁ z₂+
          dysonNormalizedResidueDoubleJumpKernel x GA GB t b z₁ z₂) := by
  have hF₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hF₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  rw [dysonCovarianceResidueOuterKernel_eq_analytic_and_doubleJump x GA GB t a b cR cL z₁ z₂
    hz₁ hz₂ h₁₂ hR₁ hR₂ hL₁ hL₂]
  dsimp only [dysonNormalizedResidueAnalyticProduct,dysonNormalizedResidueSingleJumpA,
    dysonNormalizedResidueSingleJumpB]
  field_simp [hF₁,hF₂]

theorem norm_dysonNormalizedResidueAnalyticProduct_le {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) (z₁ z₂ : ℂ) {A B : ℝ}
    (hA : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B) :
    ‖dysonNormalizedResidueAnalyticProduct x GA GB t a b z₁ z₂‖ ≤ A*B := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  dsimp only [dysonNormalizedResidueAnalyticProduct]
  simp only [norm_mul]
  calc
    _ ≤ A*B*1*1 := by
      gcongr
      · exact norm_verticalGraphCutValue_le_one GA z₁
      · exact norm_verticalGraphCutValue_sub_one_le_one GB z₁
    _ = _ := by ring

theorem norm_dysonNormalizedResidueSingleJumpA_le {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) (z₁ z₂ : ℂ) {A K : ℝ}
    (hA : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K) :
    ‖dysonNormalizedResidueSingleJumpA x GA GB t a b z₁ z₂‖ ≤ A*K/‖z₁-z₂‖ := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hKN : 0 ≤ K := (norm_nonneg _).trans hK
  dsimp only [dysonNormalizedResidueSingleJumpA]
  rw [norm_div]
  simp only [norm_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ A*K*1*1 := by
      gcongr
      · exact norm_verticalGraphCutValue_le_one GA z₁
      · exact norm_verticalGraphCutValue_sub_le_one GB z₁ z₂
    _ = _ := by ring

theorem norm_dysonNormalizedResidueSingleJumpB_le {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t b : ℝ) (z₁ z₂ : ℂ) {B : ℝ}
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B) :
    ‖dysonNormalizedResidueSingleJumpB x GA GB t b z₁ z₂‖ ≤ B/‖z₁-z₂‖ := by
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  dsimp only [dysonNormalizedResidueSingleJumpB]
  rw [norm_div]
  simp only [norm_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ B*1*1 := by
      gcongr
      · exact norm_verticalGraphCutValue_sub_le_one GA z₁ z₂
      · exact norm_verticalGraphCutValue_sub_one_le_one GB z₁
    _ = _ := by ring

end
end AggarwalHuang
