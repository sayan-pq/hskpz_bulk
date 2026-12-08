import AggarwalHuang.DeformedDysonCovarianceEnclosing
import AggarwalHuang.DysonCountConjugation
import AggarwalHuang.DysonDoubleEnclosingConjugation

/-! # Conjugation of the actual two-pole covariance kernel -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem gaussianTwoPoleLineIntegral_dyson_conj {n : ℕ} (x : Fin n → ℝ)
    (t E c : ℝ) (z₁ z₂ : ℂ) :
    gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t E c (conj z₁) (conj z₂)=
      conj (gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t E c z₁ z₂) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hF (w : ℂ) : F (conj w)=conj (F w) := gaussianInverseHeatIntegrand_dyson_conj x t E w
  have hLine (y : ℝ) : verticalLinePoint c (-y)=conj (verticalLinePoint c y) := by
    simp only [verticalLinePoint,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  change (∫ y,F (verticalLinePoint c y)/((verticalLinePoint c y-conj z₁)*(verticalLinePoint c y-conj z₂)))=
    conj (∫ y,F (verticalLinePoint c y)/((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂)))
  calc
    _ = ∫ y,F (verticalLinePoint c (-y))/
        ((verticalLinePoint c (-y)-conj z₁)*(verticalLinePoint c (-y)-conj z₂)) :=
      by
        let g (y : ℝ) := F (verticalLinePoint c y) /
          ((verticalLinePoint c y-conj z₁)*(verticalLinePoint c y-conj z₂))
        have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (Homeomorph.neg ℝ).measurableEmbedding g).symm
        exact h
    _ = _ := by
      rw [←integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change F (verticalLinePoint c (-y))/
          ((verticalLinePoint c (-y)-conj z₁)*(verticalLinePoint c (-y)-conj z₂))=
          conj (F (verticalLinePoint c y)/((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂)))
        rw [hLine,hF]
        simp only [map_div₀,map_mul,map_sub]

def dysonCovarianceTwoPoleOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  (-(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
    gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
    gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂

theorem dysonCovarianceTwoPoleOuterKernel_conj {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ) :
    dysonCovarianceTwoPoleOuterKernel x t a b cR cL (conj z₁) (conj z₂)=
      conj (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂) := by
  dsimp only [dysonCovarianceTwoPoleOuterKernel]
  rw [gaussianTwoPoleLineIntegral_dyson_conj,gaussianTwoPoleLineIntegral_dyson_conj,
    gaussianInverseHeatIntegrand_dyson_conj,gaussianInverseHeatIntegrand_dyson_conj]
  simp only [map_mul,map_neg,map_pow,map_inv₀,Complex.conj_ofReal]

end
end AggarwalHuang
