import AggarwalHuang.DysonLeftCombinedCrossQuotient
import AggarwalHuang.DysonLeftStripNormalizedQuotient
import AggarwalHuang.GaussianGraphTwoExteriorPoles

/-! # A source-derived combined mixed bound on distant left strips with no diagonal exclusion -/
namespace AggarwalHuang
open Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

theorem norm_dyson_combined_cross_left_strip_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L A X : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (GA GB : VerticalGraph) {BA MA BB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hGraphs : max (BA+1) (BB+1) ≤ L)
    (cR cL : ℝ) (z₁ z₂ : ℂ) (hLeft₁ : z₁.re ≤ -L) (hLeft₂ : z₂.re ≤ -L)
    (hR₁ : z₁.re ≤ cR) (hR₂ : z₂.re ≤ cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X) (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial x) t b
    let C := ∫ y : ℝ,‖GA.velocity y*Fa (GA.path y)‖
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂‖ ≤
      ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*C*polynomialCoeffNormSum D*(2+X)^D.natDegree*
        Real.exp (1/t)*Real.exp (-L^2/(8*t)) := by
  intro Fa D C
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let J := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂
  let Q := (Fb z₁-Fb z₂)/(Fb z₁*Fa z₂*(z₁-z₂))
  let BQ := polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp (1/t)*Real.exp (-L^2/(8*t))
  have hLA : BA+1 ≤ L := (le_max_left _ _).trans hGraphs
  have hLB : BB+1 ≤ L := (le_max_right _ _).trans hGraphs
  have hSide (G : VerticalGraph) (B : ℝ) (hB : ∀ y,|(G.path y).re| ≤ B)
      (hBL : B+1 ≤ L) (z : ℂ) (hz : z.re ≤ -L) : z.re ≤ (G.path z.im).re := by
    linarith only [hz,hBL,(abs_le.mp (hB z.im)).1]
  have hEq := dyson_combined_cross_eq_left_gaussian_quotient x GA GB t a b cR cL z₁ z₂
    (hSide GA BA hBA hLA z₁ hLeft₁) (hSide GA BA hBA hLA z₂ hLeft₂)
    (hSide GB BB hBB hLB z₁ hLeft₁) (hSide GB BB hBB hLB z₂ hLeft₂) hR₁ hR₂ hL₁ hL₂
  have hExt₁ : BA+1 ≤ |z₁.re| := by linarith only [hLeft₁,hLA,neg_le_abs z₁.re]
  have hExt₂ : BA+1 ≤ |z₂.re| := by linarith only [hLeft₂,hLA,neg_le_abs z₂.re]
  have hGauss := GA.gaussian_twoPole_exterior_integrable_integral_norm_le hBA hVA hMA
    (dysonStartingPolynomial x) ht a z₁ z₂ hExt₁ hExt₂
  have hJ : ‖J‖ ≤ C := (norm_integral_le_integral_norm _).trans hGauss.2
  have hQ : ‖Q‖ ≤ BQ := norm_dyson_left_strip_normalized_gaussian_quotient_le x ht hab hL
    ha hb hSource hA z₁ z₂ hLeft₁ hLeft₂ hX₁ hX₂ hY₁ hY₂
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hProduct := mul_le_mul hJ hQ (norm_nonneg _) hC
  change dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
    -(2*Real.pi*I:ℂ)*(t:ℂ)^2*J*Q at hEq
  rw [hEq]
  calc
    ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2*J*Q‖ = ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*(‖J‖*‖Q‖) := by
      simp only [norm_mul,norm_neg]
      ring
    _ ≤ ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*(C*BQ) := mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)
    _ = _ := by dsimp only [BQ];ring

end
end AggarwalHuang
