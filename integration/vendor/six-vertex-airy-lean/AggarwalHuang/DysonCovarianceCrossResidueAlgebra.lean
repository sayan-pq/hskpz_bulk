import AggarwalHuang.DysonCovarianceResidueAlgebra

/-!
# Exact graph--residue terms in the covariance integrand

These are pointwise identities. In particular they make no separate
absolute-integrability claim for the undamped infinite arm terms.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 600000

def gaussianTwoPoleGraphIntegral (G : VerticalGraph) (p : Polynomial ℂ)
    (t E : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ∫ y, G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/
    ((G.path y-z₁)*(G.path y-z₂)))

def dysonCovarianceGraphGraphOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
    gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
    gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂

def dysonCovarianceGraphResidueCrossOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
    gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
    gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂

def dysonCovarianceResidueGraphCrossOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
    gaussianTwoPoleResidueDifference GA (dysonStartingPolynomial x) t a cR z₁ z₂*
    gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂

theorem dysonCovarianceGraphResidueOuterKernel_eq_four_terms {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) :
    dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z₁ z₂ =
      dysonCovarianceGraphGraphOuterKernel x GA GB t a b z₁ z₂+
        dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂+
        dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z₁ z₂+
        dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z₁ z₂ := by
  unfold dysonCovarianceGraphResidueOuterKernel gaussianTwoPoleGraphResidueSum
    dysonCovarianceGraphGraphOuterKernel dysonCovarianceGraphResidueCrossOuterKernel
    dysonCovarianceResidueGraphCrossOuterKernel dysonCovarianceResidueOuterKernel
    gaussianTwoPoleGraphIntegral gaussianTwoPoleResidueDifference
  ring

theorem dysonCovarianceGraphResidueCrossOuterKernel_eq_left_cut_terms {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) (h₁₂ : z₁ ≠ z₂)
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂ =
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹/(z₁-z₂)*
          ((if (GB.path z₁.im).re < z₁.re then 0 else 1)-
            gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
              gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
                (if (GB.path z₂.im).re < z₂.re then 0 else 1)) := by
  have hFb₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hFa₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  unfold dysonCovarianceGraphResidueCrossOuterKernel gaussianTwoPoleResidueDifference
    gaussianVerticalGraphPoleResidue
  simp only [if_pos hL₁,if_pos hL₂]
  by_cases hB₁ : (GB.path z₁.im).re < z₁.re <;>
    by_cases hB₂ : (GB.path z₂.im).re < z₂.re
  all_goals simp only [hB₁,hB₂,if_true,if_false]
  all_goals field_simp [hFb₁,hFa₂,sub_ne_zero.mpr h₁₂]
  all_goals ring

theorem dysonCovarianceResidueGraphCrossOuterKernel_eq_right_cut_terms {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) (h₁₂ : z₁ ≠ z₂)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) :
    dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z₁ z₂ =
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹/(z₁-z₂)*
          (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₁/
            gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂*
              (if (GA.path z₁.im).re < z₁.re then 1 else 0)-
                (if (GA.path z₂.im).re < z₂.re then 1 else 0)) := by
  have hFb₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hFa₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  unfold dysonCovarianceResidueGraphCrossOuterKernel gaussianTwoPoleResidueDifference
    gaussianVerticalGraphPoleResidue
  simp only [if_neg hR₁.asymm,if_neg hR₂.asymm]
  by_cases hA₁ : (GA.path z₁.im).re < z₁.re <;>
    by_cases hA₂ : (GA.path z₂.im).re < z₂.re
  all_goals simp only [hA₁,hA₂,if_true,if_false]
  all_goals field_simp [hFb₁,hFa₂,sub_ne_zero.mpr h₁₂]
  all_goals ring

end
end AggarwalHuang
