import AggarwalHuang.DysonLeftGraphResidueKernels
import AggarwalHuang.DysonCovarianceCombinedCrossIntegral
import AggarwalHuang.DysonResidueJumpDecomposition

/-! # One far point leaves the other point's graph cuts explicit in the original cross kernel -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonCovarianceResidueGraphCrossOuterKernel_eq_cut_rational_exponential {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) :
    dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z₁ z₂=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonExponentialGraphCrossKernel x t b a GB z₁ z₂*verticalGraphCutValue GA z₁+
          dysonRationalGraphCrossKernel x t b GB z₂ z₁*verticalGraphCutValue GA z₂) := by
  by_cases h₁₂ : z₁=z₂
  · subst z₂
    simp only [dysonCovarianceResidueGraphCrossOuterKernel,gaussianTwoPoleResidueDifference,
      sub_self,mul_zero,div_zero,dysonRationalGraphCrossKernel,dysonExponentialGraphCrossKernel,zero_mul,add_zero]
  · rw [dysonCovarianceResidueGraphCrossOuterKernel_eq_right_cut_terms x GA GB t a b cR z₁ z₂ hz₁ hz₂ h₁₂ hR₁ hR₂]
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let δ := (b-a)/t
    let χ₁ := verticalGraphCutValue GA z₁
    let χ₂ := verticalGraphCutValue GA z₂
    have hFa₁ : Fa z₁ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₁ hz₁
    have hFa₂ : Fa z₂ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
    have hFb₁ : Fb z₁ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
    have hColor := dyson_exponential_branch_coefficient_color_conversion x ht b a hz₁
    change Complex.exp (-((δ*(b+a)/2:ℝ):ℂ))*(Fa z₁)⁻¹*Complex.exp ((δ:ℂ)*z₁)=(Fb z₁)⁻¹ at hColor
    have hGauge : Complex.exp (-((δ*(b+a)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*z₁)=Fa z₁/Fb z₁ := by
      calc
        _=(Complex.exp (-((δ*(b+a)/2:ℝ):ℂ))*(Fa z₁)⁻¹*Complex.exp ((δ:ℂ)*z₁))*Fa z₁ := by
          field_simp [hFa₁]
        _=(Fb z₁)⁻¹*Fa z₁ := congrArg (fun w : ℂ => w*Fa z₁) hColor
        _=_ := by ring
    unfold dysonRationalGraphCrossKernel dysonExponentialGraphCrossKernel
    rw [gaussianTwoPoleGraphIntegral_swap GB (dysonStartingPolynomial x) t b z₁ z₂]
    change (2*Real.pi*I:ℂ)*(t:ℂ)^2*gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂*
      (Fb z₁)⁻¹/(z₁-z₂)*(Fa z₁/Fa z₂*χ₁-χ₂)=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (Complex.exp (-((δ*(b+a)/2:ℝ):ℂ))*(Fa z₂)⁻¹*Complex.exp ((δ:ℂ)*z₁)*
          gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂/(z₁-z₂)*χ₁+
         (Fb z₁)⁻¹*gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂/(z₂-z₁)*χ₂)
    have hReorder : Complex.exp (-((δ*(b+a)/2:ℝ):ℂ))*(Fa z₂)⁻¹*Complex.exp ((δ:ℂ)*z₁)=
        (Fa z₁/Fb z₁)*(Fa z₂)⁻¹ := by rw [←hGauge];ring
    rw [hReorder,show z₂-z₁= -(z₁-z₂) by ring]
    field_simp [hFa₂,hFb₁,sub_ne_zero.mpr h₁₂]
    ring

theorem dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (-(dysonRationalGraphCrossKernel x t a GA z₁ z₂)*(1-verticalGraphCutValue GB z₁)-
          dysonExponentialGraphCrossKernel x t a b GA z₂ z₁*(1-verticalGraphCutValue GB z₂)+
          dysonExponentialGraphCrossKernel x t b a GB z₁ z₂*verticalGraphCutValue GA z₁+
          dysonRationalGraphCrossKernel x t b GB z₂ z₁*verticalGraphCutValue GA z₂) := by
  have hChi (G : VerticalGraph) (z : ℂ) : (if (G.path z.im).re < z.re then (0:ℂ) else 1)=1-verticalGraphCutValue G z := by
    unfold verticalGraphCutValue
    split_ifs <;> norm_num
  unfold dysonCovarianceCombinedCrossOuterKernel
  rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cL z₁ z₂ hz₁ hz₂ hL₁ hL₂,
    dysonCovarianceResidueGraphCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cR z₁ z₂ hz₁ hz₂ hR₁ hR₂,
    hChi GB z₁,hChi GB z₂]
  ring

theorem dyson_combined_cross_first_left_eq_principal_add_cut_error {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hSideA : z₁.re < (GA.path z₁.im).re) (hSideB : z₁.re < (GB.path z₁.im).re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t a GA z₁ z₂+dysonExponentialGraphCrossKernel x t a b GA z₂ z₁)+
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t b GB z₂ z₁*verticalGraphCutValue GA z₂+dysonExponentialGraphCrossKernel x t a b GA z₂ z₁*verticalGraphCutValue GB z₂) := by
  have h := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cR cL z₁ z₂
    hz₁ hz₂ hL₁ hL₂ hR₁ hR₂
  have hCutA : verticalGraphCutValue GA z₁=0 := if_neg (not_lt_of_ge hSideA.le)
  have hCutB : verticalGraphCutValue GB z₁=0 := if_neg (not_lt_of_ge hSideB.le)
  rw [hCutA,hCutB] at h
  exact h.trans (by ring)

theorem dyson_combined_cross_first_right_eq_principal_sub_cut_error {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hSideA : (GA.path z₁.im).re < z₁.re) (hSideB : (GB.path z₁.im).re < z₁.re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t b GB z₂ z₁+dysonExponentialGraphCrossKernel x t b a GB z₁ z₂)-
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t b GB z₂ z₁*(1-verticalGraphCutValue GA z₂)+dysonExponentialGraphCrossKernel x t a b GA z₂ z₁*(1-verticalGraphCutValue GB z₂)) := by
  have h := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cR cL z₁ z₂
    hz₁ hz₂ hL₁ hL₂ hR₁ hR₂
  have hCutA : verticalGraphCutValue GA z₁=1 := if_pos hSideA
  have hCutB : verticalGraphCutValue GB z₁=1 := if_pos hSideB
  rw [hCutA,hCutB] at h
  exact h.trans (by ring)

theorem dyson_combined_cross_second_left_eq_principal_add_cut_error {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hSideA : z₂.re < (GA.path z₂.im).re) (hSideB : z₂.re < (GB.path z₂.im).re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t a GA z₁ z₂+dysonExponentialGraphCrossKernel x t a b GA z₂ z₁)+
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t a GA z₁ z₂*verticalGraphCutValue GB z₁+dysonExponentialGraphCrossKernel x t b a GB z₁ z₂*verticalGraphCutValue GA z₁) := by
  have h := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cR cL z₁ z₂
    hz₁ hz₂ hL₁ hL₂ hR₁ hR₂
  have hCutA : verticalGraphCutValue GA z₂=0 := if_neg (not_lt_of_ge hSideA.le)
  have hCutB : verticalGraphCutValue GB z₂=0 := if_neg (not_lt_of_ge hSideB.le)
  rw [hCutA,hCutB] at h
  exact h.trans (by ring)

theorem dyson_combined_cross_second_right_eq_principal_sub_cut_error {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hSideA : (GA.path z₂.im).re < z₂.re) (hSideB : (GB.path z₂.im).re < z₂.re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonRationalGraphCrossKernel x t b GB z₂ z₁+dysonExponentialGraphCrossKernel x t b a GB z₁ z₂)-
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*(dysonExponentialGraphCrossKernel x t b a GB z₁ z₂*(1-verticalGraphCutValue GA z₁)+dysonRationalGraphCrossKernel x t a GA z₁ z₂*(1-verticalGraphCutValue GB z₁)) := by
  have h := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cR cL z₁ z₂
    hz₁ hz₂ hL₁ hL₂ hR₁ hR₂
  have hCutA : verticalGraphCutValue GA z₂=1 := if_pos hSideA
  have hCutB : verticalGraphCutValue GB z₂=1 := if_pos hSideB
  rw [hCutA,hCutB] at h
  exact h.trans (by ring)

end
end AggarwalHuang
