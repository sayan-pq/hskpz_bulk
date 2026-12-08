import AggarwalHuang.DysonCovarianceCombinedCrossIntegral

/-! # The original combined cross expression has one regular quotient on the right -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_combined_cross_eq_right_gaussian_quotient {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : (GA.path z₁.im).re < z₁.re) (hA₂ : (GA.path z₂.im).re < z₂.re)
    (hB₁ : (GB.path z₁.im).re < z₁.re) (hB₂ : (GB.path z₂.im).re < z₂.re)
    (hR₁ : z₁.re ≤ cR) (hR₂ : z₂.re ≤ cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂*
          ((Fa z₁-Fa z₂)/(Fb z₁*Fa z₂*(z₁-z₂))) := by
  intro Fa Fb
  unfold dysonCovarianceCombinedCrossOuterKernel dysonCovarianceGraphResidueCrossOuterKernel
    dysonCovarianceResidueGraphCrossOuterKernel gaussianTwoPoleResidueDifference gaussianVerticalGraphPoleResidue
  simp only [if_pos hA₁,if_pos hA₂,if_pos hB₁,if_pos hB₂,
    if_neg (not_lt_of_ge hR₁),if_neg (not_lt_of_ge hR₂),if_pos hL₁,if_pos hL₂,
    sub_zero,mul_zero,sub_self,zero_div,zero_add,mul_one]
  dsimp only [Fa,Fb]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end AggarwalHuang
