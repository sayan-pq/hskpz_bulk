import AggarwalHuang.DysonCovarianceResidueAlgebra

/-!
# Analytic differences and graph-cut jumps in the residue product

Only the product of the two indicator jumps has a squared pole. Its
remaining multiplicative factor is one actual Gaussian phase ratio.
-/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 600000

def verticalGraphCutValue (G : VerticalGraph) (z : ℂ) : ℂ :=
  if (G.path z.im).re < z.re then 1 else 0

def gaussianAnalyticDividedDifference (p : Polynomial ℂ) (t E : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  dslope (gaussianInverseHeatIntegrand p t E) z₂ z₁

theorem differentiable_gaussianAnalyticDividedDifference (p : Polynomial ℂ) (t E : ℝ) (z₂ : ℂ) :
    Differentiable ℂ (fun z₁ => gaussianAnalyticDividedDifference p t E z₁ z₂) :=
  differentiable_dslope_entire (differentiable_gaussianInverseHeatIntegrand p t E) z₂

theorem norm_verticalGraphCutValue_sub_le_one (G : VerticalGraph) (w z : ℂ) :
    ‖verticalGraphCutValue G w-verticalGraphCutValue G z‖ ≤ 1 := by
  by_cases hW : (G.path w.im).re < w.re <;> by_cases hZ : (G.path z.im).re < z.re <;>
    simp [verticalGraphCutValue,hW,hZ]

theorem verticalGraphCutValue_sub_ne_zero_iff (G : VerticalGraph) (w z : ℂ) :
    verticalGraphCutValue G w-verticalGraphCutValue G z ≠ 0 ↔
      ((G.path w.im).re < w.re) ≠ ((G.path z.im).re < z.re) := by
  by_cases hW : (G.path w.im).re < w.re <;> by_cases hZ : (G.path z.im).re < z.re <;>
    simp [verticalGraphCutValue,hW,hZ]

theorem measurable_verticalGraphCutValue (G : VerticalGraph) : Measurable (verticalGraphCutValue G) := by
  have hSet : MeasurableSet {z : ℂ | (G.path z.im).re < z.re} :=
    measurableSet_lt ((Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im)).measurable)
      Complex.continuous_re.measurable
  exact Measurable.ite hSet measurable_const measurable_const

theorem cut_weighted_divided_difference {F₁ F₂ χ₁ χ₂ d : ℂ} :
    (F₁*χ₁-F₂*χ₂)/d = ((F₁-F₂)/d)*χ₁+(F₂/d)*(χ₁-χ₂) := by
  simp only [div_eq_mul_inv]
  ring

theorem gaussianAnalyticDividedDifference_of_ne (p : Polynomial ℂ) (t E : ℝ)
    {z₁ z₂ : ℂ} (h : z₁ ≠ z₂) :
    gaussianAnalyticDividedDifference p t E z₁ z₂ =
      (gaussianInverseHeatIntegrand p t E z₁-gaussianInverseHeatIntegrand p t E z₂)/(z₁-z₂) := by
  rw [gaussianAnalyticDividedDifference,dslope_of_ne _ h,slope_def_field]

theorem gaussianTwoPoleResidueDifference_eq_analytic_and_jump
    (G : VerticalGraph) (p : Polynomial ℂ) (t E c : ℝ) (z₁ z₂ : ℂ)
    (h₁₂ : z₁ ≠ z₂) (hExterior : (c < z₁.re) ↔ (c < z₂.re)) :
    gaussianTwoPoleResidueDifference G p t E c z₁ z₂ =
      (2*Real.pi*I:ℂ)*
        (gaussianAnalyticDividedDifference p t E z₁ z₂*
          (verticalGraphCutValue G z₁-(if c < z₁.re then 1 else 0))+
          (gaussianInverseHeatIntegrand p t E z₂/(z₁-z₂))*
            (verticalGraphCutValue G z₁-verticalGraphCutValue G z₂)) := by
  rw [gaussianAnalyticDividedDifference_of_ne p t E h₁₂]
  unfold gaussianTwoPoleResidueDifference gaussianVerticalGraphPoleResidue verticalGraphCutValue
  by_cases hC : c < z₁.re
  · have hC₂ := hExterior.mp hC
    simp only [if_pos hC,if_pos hC₂]
    simp only [div_eq_mul_inv]
    ring
  · have hC₂ : ¬c < z₂.re := fun h => hC (hExterior.mpr h)
    simp only [if_neg hC,if_neg hC₂]
    simp only [div_eq_mul_inv]
    ring

def dysonNormalizedResidueDoubleJumpKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t b : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*
    (verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂)*
    (verticalGraphCutValue GB z₁-verticalGraphCutValue GB z₂)/(z₁-z₂)^2

theorem measurable_dysonNormalizedResidueDoubleJumpKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t b : ℝ) :
    Measurable (fun z : (ℂ × ℂ) => dysonNormalizedResidueDoubleJumpKernel x GA GB t b z.1 z.2) := by
  have hF := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hA := measurable_verticalGraphCutValue GA
  have hB := measurable_verticalGraphCutValue GB
  exact ((((hF.comp measurable_snd).div (hF.comp measurable_fst)).mul
    ((hA.comp measurable_fst).sub (hA.comp measurable_snd))).mul
      ((hB.comp measurable_fst).sub (hB.comp measurable_snd))).div
        ((measurable_fst.sub measurable_snd).pow_const 2)

theorem norm_dysonNormalizedResidueDoubleJumpKernel_le {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t b : ℝ) (z₁ z₂ : ℂ) {K : ℝ}
    (hRatio : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K) :
    ‖dysonNormalizedResidueDoubleJumpKernel x GA GB t b z₁ z₂‖ ≤ K/‖z₁-z₂‖^2 := by
  have hA := norm_verticalGraphCutValue_sub_le_one GA z₁ z₂
  have hB := norm_verticalGraphCutValue_sub_le_one GB z₁ z₂
  dsimp only [dysonNormalizedResidueDoubleJumpKernel]
  rw [norm_div,norm_pow,norm_mul,norm_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hOne := mul_le_of_le_one_right (norm_nonneg
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)) hA
  have hTwo := mul_le_of_le_one_right (mul_nonneg (norm_nonneg
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)) (norm_nonneg (verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂))) hB
  exact hTwo.trans (hOne.trans hRatio)

theorem dysonNormalizedResidueDoubleJumpKernel_eq_zero_of_cut_agreement {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t b : ℝ) (z₁ z₂ : ℂ)
    (hAgree : ((GA.path z₁.im).re < z₁.re) = ((GA.path z₂.im).re < z₂.re) ∨
      ((GB.path z₁.im).re < z₁.re) = ((GB.path z₂.im).re < z₂.re)) :
    dysonNormalizedResidueDoubleJumpKernel x GA GB t b z₁ z₂ = 0 := by
  rcases hAgree with hA|hB
  · have hZero : verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂=0 := by
      by_contra h
      exact (verticalGraphCutValue_sub_ne_zero_iff GA z₁ z₂).mp h hA
    simp only [dysonNormalizedResidueDoubleJumpKernel,hZero,mul_zero,zero_mul,zero_div]
  · have hZero : verticalGraphCutValue GB z₁-verticalGraphCutValue GB z₂=0 := by
      by_contra h
      exact (verticalGraphCutValue_sub_ne_zero_iff GB z₁ z₂).mp h hB
    simp only [dysonNormalizedResidueDoubleJumpKernel,hZero,mul_zero,zero_div]

theorem dysonCovarianceResidueOuterKernel_eq_analytic_and_doubleJump {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) (h₁₂ : z₁ ≠ z₂)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    let p := dysonStartingPolynomial x
    let Fa := gaussianInverseHeatIntegrand p t a
    let Fb := gaussianInverseHeatIntegrand p t b
    let A := gaussianAnalyticDividedDifference p t a z₁ z₂
    let B := gaussianAnalyticDividedDifference p t b z₁ z₂
    let χa := verticalGraphCutValue GA
    let χb := verticalGraphCutValue GB
    let C := (2*Real.pi*I:ℂ)
    dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z₁ z₂ =
      ((t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*C^2*
        (A*B*χa z₁*(χb z₁-1)+
          A*χa z₁*(Fb z₂/(z₁-z₂))*(χb z₁-χb z₂)+
          (Fa z₂/(z₁-z₂))*(χa z₁-χa z₂)*B*(χb z₁-1))+
        C^2*(t:ℂ)^2*dysonNormalizedResidueDoubleJumpKernel x GA GB t b z₁ z₂ := by
  intro p Fa Fb A B χa χb C
  have hF₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hF₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  have hA := gaussianTwoPoleResidueDifference_eq_analytic_and_jump GA p t a cR z₁ z₂ h₁₂
    (iff_of_false hR₁.asymm hR₂.asymm)
  have hB := gaussianTwoPoleResidueDifference_eq_analytic_and_jump GB p t b cL z₁ z₂ h₁₂
    (iff_of_true hL₁ hL₂)
  simp only [if_neg hR₁.asymm,if_pos hL₁,sub_zero] at hA hB
  unfold dysonCovarianceResidueOuterKernel
  rw [hA,hB]
  dsimp only [dysonNormalizedResidueDoubleJumpKernel,p,Fa,Fb,A,B,χa,χb,C]
  field_simp [hF₁,hF₂,sub_ne_zero.mpr h₁₂]
  ring

end
end AggarwalHuang
