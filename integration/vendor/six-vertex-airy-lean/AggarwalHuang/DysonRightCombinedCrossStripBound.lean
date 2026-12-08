import AggarwalHuang.DysonRightCombinedCrossQuotient
import AggarwalHuang.DysonRightStripNormalizedQuotient
import AggarwalHuang.GaussianGraphTwoExteriorPoles

/-! # The original combined cross kernel decays on the right closing strips without a diagonal exclusion -/
namespace AggarwalHuang
open Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

theorem norm_dyson_combined_cross_right_strip_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L A X : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (GA GB : VerticalGraph) {BA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hGraphs : max (BA+1) (BB+1) ≤ L)
    (cR cL : ℝ) (z₁ z₂ : ℂ) (hRight₁ : L ≤ z₁.re) (hRight₂ : L ≤ z₂.re)
    (hR₁ : z₁.re ≤ cR) (hR₂ : z₂.re ≤ cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X) (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial (fun i => -x i)) t (-a)
    let C := ∫ y : ℝ,‖GB.velocity y*Fb (GB.path y)‖
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂‖ ≤
      ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*C*polynomialCoeffNormSum D*(2+X)^D.natDegree*
        Real.exp (1/t)*Real.exp (-L^2/(8*t)) := by
  intro Fb D C
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let J := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂
  let Q := (Fa z₁-Fa z₂)/(Fb z₁*Fa z₂*(z₁-z₂))
  let BQ := polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp (1/t)*Real.exp (-L^2/(8*t))
  have hLA : BA+1 ≤ L := (le_max_left _ _).trans hGraphs
  have hLB : BB+1 ≤ L := (le_max_right _ _).trans hGraphs
  have hSide (G : VerticalGraph) (B : ℝ) (hB : ∀ y,|(G.path y).re| ≤ B)
      (hBL : B+1 ≤ L) (z : ℂ) (hz : L ≤ z.re) : (G.path z.im).re < z.re := by
    linarith only [hz,hBL,(abs_le.mp (hB z.im)).2]
  have hEq := dyson_combined_cross_eq_right_gaussian_quotient x GA GB t a b cR cL z₁ z₂
    (hSide GA BA hBA hLA z₁ hRight₁) (hSide GA BA hBA hLA z₂ hRight₂)
    (hSide GB BB hBB hLB z₁ hRight₁) (hSide GB BB hBB hLB z₂ hRight₂) hR₁ hR₂ hL₁ hL₂
  have hExt₁ : BB+1 ≤ |z₁.re| := hLB.trans (hRight₁.trans (le_abs_self _))
  have hExt₂ : BB+1 ≤ |z₂.re| := hLB.trans (hRight₂.trans (le_abs_self _))
  have hGauss := GB.gaussian_twoPole_exterior_integrable_integral_norm_le hBB hVB hMB
    (dysonStartingPolynomial x) ht b z₁ z₂ hExt₁ hExt₂
  have hJ : ‖J‖ ≤ C := (norm_integral_le_integral_norm _).trans hGauss.2
  have hQ : ‖Q‖ ≤ BQ := norm_dyson_right_strip_normalized_gaussian_quotient_le x ht hab hL
    ha hb hSource hA z₁ z₂ hRight₁ hRight₂ hX₁ hX₂ hY₁ hY₂
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hProduct := mul_le_mul hJ hQ (norm_nonneg _) hC
  change dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
    (2*Real.pi*I:ℂ)*(t:ℂ)^2*J*Q at hEq
  rw [hEq]
  calc
    ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2*J*Q‖ = ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*(‖J‖*‖Q‖) := by
      simp only [norm_mul]
      ring
    _ ≤ ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*(C*BQ) := mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)
    _ = _ := by dsimp only [BQ];ring

end
end AggarwalHuang
