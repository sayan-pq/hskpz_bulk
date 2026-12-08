import AggarwalHuang.DysonCovarianceGraphResidueSubstitution
import AggarwalHuang.DysonCriticalPhaseValueContinuity

/-!
# Exact algebra of the residue-residue part of the covariance

When the two graph cuts agree with their ascent-arm labels, equal-arm
terms vanish. The opposite-arm terms are one plain and one
observation-exponential double pole. This is a pointwise identity; no
absolute-integrability assertion for the infinite residue tails is made.
-/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 700000

def gaussianTwoPoleResidueDifference (G : VerticalGraph) (p : Polynomial ℂ)
    (t E c : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianVerticalGraphPoleResidue G p t E c z₁-
    gaussianVerticalGraphPoleResidue G p t E c z₂)/(z₁-z₂)

def dysonCovarianceResidueOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
    gaussianTwoPoleResidueDifference GA (dysonStartingPolynomial x) t a cR z₁ z₂*
    gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂

theorem dyson_gaussian_cross_observation_ratio {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i, z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i, z₂ ≠ (x i:ℂ)) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₁*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹ =
        Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂)) := by
  have hRatio := Complex.exp_add
    (finiteDysonPhase t a x z₁-finiteDysonPhase t b x z₁)
    (finiteDysonPhase t b x z₂-finiteDysonPhase t a x z₂)
  rw [exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b hz₁ hz₁,
    exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a hz₂ hz₂] at hRatio
  have hPhase : (finiteDysonPhase t a x z₁-finiteDysonPhase t b x z₁)+
      (finiteDysonPhase t b x z₂-finiteDysonPhase t a x z₂) =
        (((b-a)/t:ℝ):ℂ)*(z₁-z₂) := by
    rw [finiteDysonPhase_observation_sub x ht a b z₁,
      finiteDysonPhase_observation_sub x ht b a z₂]
    push_cast
    ring
  rw [hPhase] at hRatio
  convert hRatio.symm using 1
  ring

theorem dysonCovarianceResidueOuterKernel_eq_arm_cases {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i, z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i, z₂ ≠ (x i:ℂ)) (h₁₂ : z₁ ≠ z₂)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂]
    (hA₁ : (GA.path z₁.im).re < z₁.re ↔ P₁) (hA₂ : (GA.path z₂.im).re < z₂.re ↔ P₂)
    (hB₁ : (GB.path z₁.im).re < z₁.re ↔ P₁) (hB₂ : (GB.path z₂.im).re < z₂.re ↔ P₂) :
    dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z₁ z₂ =
      if P₁ then (if P₂ then 0 else
        -(((2*Real.pi:ℝ):ℂ)^2*(t:ℂ)^2)*Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))/(z₁-z₂)^2)
      else (if P₂ then -(((2*Real.pi:ℝ):ℂ)^2*(t:ℂ)^2)/(z₁-z₂)^2 else 0) := by
  classical
  have hFa₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  have hFb₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hRatio := dyson_gaussian_cross_observation_ratio x ht a b z₁ z₂ hz₁ hz₂
  dsimp only [dysonCovarianceResidueOuterKernel,gaussianTwoPoleResidueDifference,
    gaussianVerticalGraphPoleResidue]
  simp only [hA₁,hA₂,hB₁,hB₂,if_neg hR₁.asymm,if_neg hR₂.asymm,
    if_pos hL₁,if_pos hL₂]
  rw [←hRatio]
  by_cases h₁ : P₁ <;> by_cases h₂ : P₂
  all_goals simp [h₁,h₂]
  all_goals field_simp [hFa₂,hFb₁,sub_ne_zero.mpr h₁₂]
  all_goals simp only [Complex.I_sq]
  all_goals ring

end
end AggarwalHuang
