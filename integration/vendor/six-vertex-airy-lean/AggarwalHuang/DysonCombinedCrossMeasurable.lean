import AggarwalHuang.DysonCovarianceCombinedCrossIntegral
import AggarwalHuang.DysonResidueJumpDecomposition
import AggarwalHuang.GaussianGraphCauchyMeasurable

/-! # The combined cap kernel is Borel even at coincident contour points -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem measurable_gaussianTwoPoleGraphIntegral (G : VerticalGraph) (p : Polynomial ℂ) (t E : ℝ) :
    Measurable (fun z : ℂ × ℂ => gaussianTwoPoleGraphIntegral G p t E z.1 z.2) := by
  let F := gaussianInverseHeatIntegrand p t E
  let K : (ℂ × ℂ) × ℝ → ℂ := fun z => G.velocity z.2*
    (F (G.path z.2)/((G.path z.2-z.1.1)*(G.path z.2-z.1.2)))
  have hPath : Measurable (fun z : (ℂ × ℂ) × ℝ => G.path z.2) := G.continuous_path.measurable.comp measurable_snd
  have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand p t E).continuous.measurable
  have hK : Measurable K := (G.measurable_velocity.comp measurable_snd).mul
    ((hF.comp hPath).div ((hPath.sub measurable_fst.fst).mul (hPath.sub measurable_fst.snd)))
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_gaussianVerticalGraphPoleResidue (G : VerticalGraph) (p : Polynomial ℂ) (t E c : ℝ) :
    Measurable (gaussianVerticalGraphPoleResidue G p t E c) := by
  have hF := (differentiable_gaussianInverseHeatIntegrand p t E).continuous.measurable
  have hExterior : Measurable (fun z : ℂ => if c < z.re then (1:ℂ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_re) measurable_const measurable_const
  exact (measurable_const.mul hF).mul ((measurable_verticalGraphCutValue G).sub hExterior)

theorem measurable_gaussianTwoPoleResidueDifference (G : VerticalGraph) (p : Polynomial ℂ) (t E c : ℝ) :
    Measurable (fun z : ℂ × ℂ => gaussianTwoPoleResidueDifference G p t E c z.1 z.2) := by
  have h := measurable_gaussianVerticalGraphPoleResidue G p t E c
  exact ((h.comp measurable_fst).sub (h.comp measurable_snd)).div (measurable_fst.sub measurable_snd)

theorem measurable_dysonCovarianceCombinedCrossOuterKernel {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z.1 z.2) := by
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hPref : Measurable (fun z : ℂ × ℂ => (t:ℂ)^2*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z.1)⁻¹*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z.2)⁻¹) :=
    (measurable_const.mul (hFb.comp measurable_fst).inv).mul (hFa.comp measurable_snd).inv
  exact ((hPref.mul (measurable_gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a)).mul
    (measurable_gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL)).add
      ((hPref.mul (measurable_gaussianTwoPoleResidueDifference GA (dysonStartingPolynomial x) t a cR)).mul
        (measurable_gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b))

end
end AggarwalHuang
