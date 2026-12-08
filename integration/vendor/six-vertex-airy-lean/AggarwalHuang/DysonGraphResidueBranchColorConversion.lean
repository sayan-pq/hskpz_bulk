import AggarwalHuang.DysonGraphResidueExactBranchCorrection
import AggarwalHuang.DysonLeftGraphCountHolomorphic
import AggarwalHuang.DysonCriticalPhaseValueContinuity

/-! # Both original observation colors give the same exact graph-count branch correction -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_exponential_branch_coefficient_color_conversion {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) {v : ℂ} (hv : ∀ i,v ≠ (x i:ℂ)) :
    Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v)=
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹ := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hFa : Fa v ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a v hv
  have hFb : Fb v ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b v hv
  have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a hv hv
  rw [finiteDysonPhase_observation_sub x ht b a] at hRatio
  have hExp : Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v)=Fb v/Fa v := by
    rw [←Complex.exp_add]
    calc
      _ = Complex.exp (((a-b:ℝ):ℂ)/(t:ℂ)*(v-(((b+a)/2:ℝ):ℂ))) := by
        congr 1
        push_cast
        ring
      _ = _ := hRatio
  change _=(Fa v)⁻¹
  calc
    _ = (Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v))*(Fb v)⁻¹ := by ring
    _ = _ := by rw [hExp];field_simp

theorem dyson_normalized_rational_graph_branch_correction_eq_count {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {v : ℂ} (hVG : (G.path v.im).re ≠ v.re) (D : ℂ) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E v)⁻¹*D*
      (∫ y,G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path y)/(G.path y-v)^2))=
      D*dysonGraphCountIntegrand x t E G v := by
  rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole G hB hVel hM
    (dysonStartingPolynomial x) ht E v hVG]
  unfold dysonGraphCountIntegrand
  ring

theorem dyson_normalized_exponential_graph_branch_correction_eq_count {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {v : ℂ} (hv : ∀ i,v ≠ (x i:ℂ))
    (hVG : (G.path v.im).re ≠ v.re) (D : ℂ) :
    Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v)*D*
      (∫ y,G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)/(G.path y-v)^2))=
      D*dysonGraphCountIntegrand x t a G v := by
  rw [dyson_exponential_branch_coefficient_color_conversion x ht a b hv]
  exact dyson_normalized_rational_graph_branch_correction_eq_count x ht a G hB hVel hM hVG D

end
end AggarwalHuang
