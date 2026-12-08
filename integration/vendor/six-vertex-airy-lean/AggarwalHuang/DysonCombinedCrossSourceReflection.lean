import AggarwalHuang.DysonCovarianceCrossSourceReflection
import AggarwalHuang.DysonFarLeftSecondCapNativeIntegral

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem dysonCovarianceResidueGraphCrossOuterKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cL : ℝ) (z₁ z₂ : ℂ)
    (hB₁ : (GB.path z₁.im).re ≠ z₁.re) (hB₂ : (GB.path z₂.im).re ≠ z₂.re)
    (hL₁ : cL ≠ z₁.re) (hL₂ : cL ≠ z₂.re) :
    dysonCovarianceResidueGraphCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj
      t (-b) (-a) (-cL) (-conj z₂) (-conj z₁)=
      conj (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂) := by
  unfold dysonCovarianceGraphResidueCrossOuterKernel dysonCovarianceResidueGraphCrossOuterKernel
  rw [gaussianInverseHeatIntegrand_neg_conj_source,gaussianInverseHeatIntegrand_neg_conj_source,
    gaussianTwoPoleGraphIntegral_neg_conj_source,
    gaussianTwoPoleResidueDifference_neg_conj_source x GB t b cL z₂ z₁ hB₂ hB₁ hL₂ hL₁,
    gaussianTwoPoleGraphIntegral_swap GA,gaussianTwoPoleResidueDifference_swap GB]
  simp only [map_mul,map_pow,map_inv₀,Complex.conj_ofReal,mul_inv_rev]
  let s := (-1:ℂ)^n
  have hs : s ≠ 0 := pow_ne_zero n (by norm_num : (-1:ℂ) ≠ 0)
  calc
    _ = (s⁻¹*s)*(s⁻¹*s)*conj
      (((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
        gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
        gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂) := by
      simp only [s,map_mul,map_pow,map_inv₀,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hs]
      simp only [one_mul,map_mul,map_pow,map_inv₀,Complex.conj_ofReal]

theorem dysonCovarianceCombinedCrossOuterKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : (GA.path z₁.im).re ≠ z₁.re) (hA₂ : (GA.path z₂.im).re ≠ z₂.re)
    (hB₁ : (GB.path z₁.im).re ≠ z₁.re) (hB₂ : (GB.path z₂.im).re ≠ z₂.re)
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re) (hL₁ : cL ≠ z₁.re) (hL₂ : cL ≠ z₂.re) :
    dysonCovarianceCombinedCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t
      (-b) (-a) (-cL) (-cR) (-conj z₂) (-conj z₁)=
      conj (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂) := by
  unfold dysonCovarianceCombinedCrossOuterKernel
  rw [dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source x GA GB t a b cR z₁ z₂ hA₁ hA₂ hR₁ hR₂,
    dysonCovarianceResidueGraphCrossOuterKernel_neg_conj_source x GA GB t a b cL z₁ z₂ hB₁ hB₂ hL₁ hL₂,map_add,add_comm]

theorem negConj_radial_deriv (S : ℝ → ℂ) (hD : Differentiable ℝ S) (r : ℝ) :
    deriv (fun q => -conj (S (-q))) r=conj (deriv S (-r)) := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r ((hD (-r)).hasDerivAt.scomp r (hasDerivAt_neg r))
  have hN := h.neg
  simpa only [Function.comp_def,Pi.neg_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,neg_mul,map_neg,neg_neg,neg_smul,one_smul] using hN.deriv

end
end AggarwalHuang
