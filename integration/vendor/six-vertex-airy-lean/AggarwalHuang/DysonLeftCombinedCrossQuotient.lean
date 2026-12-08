import AggarwalHuang.DysonCovarianceCombinedCrossIntegral

/-! # The original combined cross expression has one regular quotient on the left -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_combined_cross_eq_left_gaussian_quotient {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : z₁.re ≤ (GA.path z₁.im).re) (hA₂ : z₂.re ≤ (GA.path z₂.im).re)
    (hB₁ : z₁.re ≤ (GB.path z₁.im).re) (hB₂ : z₂.re ≤ (GB.path z₂.im).re)
    (hR₁ : z₁.re ≤ cR) (hR₂ : z₂.re ≤ cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
          ((Fb z₁-Fb z₂)/(Fb z₁*Fa z₂*(z₁-z₂))) := by
  intro Fa Fb
  unfold dysonCovarianceCombinedCrossOuterKernel dysonCovarianceGraphResidueCrossOuterKernel
    dysonCovarianceResidueGraphCrossOuterKernel gaussianTwoPoleResidueDifference gaussianVerticalGraphPoleResidue
  simp only [if_neg (not_lt_of_ge hA₁),if_neg (not_lt_of_ge hA₂),
    if_neg (not_lt_of_ge hB₁),if_neg (not_lt_of_ge hB₂),
    if_neg (not_lt_of_ge hR₁),if_neg (not_lt_of_ge hR₂),if_pos hL₁,if_pos hL₂,
    mul_zero,sub_self,zero_div,zero_mul,add_zero,zero_sub]
  dsimp only [Fa,Fb]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end AggarwalHuang
