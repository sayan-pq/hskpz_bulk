import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.DysonGraphResidueBranchColorConversion
import AggarwalHuang.DysonCovarianceCrossSourceReflection

/-! # Original left graph-residue kernels and their exact observation tilt -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

def dysonRationalGraphCrossKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (G : VerticalGraph) (z v : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹*
    gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(z-v)

def dysonExponentialGraphCrossKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G : VerticalGraph) (z v : ℂ) : ℂ :=
  let δ := (a-b)/t
  Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
      Complex.exp ((δ:ℂ)*z)*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(z-v)

theorem dysonExponentialGraphCrossKernel_eq_tilt_rational {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph) (z v : ℂ)
    (hv : ∀ i,v ≠ (x i:ℂ)) :
    dysonExponentialGraphCrossKernel x t a b G z v=
      Complex.exp ((((a-b)/t:ℝ):ℂ)*(z-v))*dysonRationalGraphCrossKernel x t a G z v := by
  let δ := (a-b)/t
  have hExp : Complex.exp ((δ:ℂ)*z)=Complex.exp ((δ:ℂ)*v)*Complex.exp ((δ:ℂ)*(z-v)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  unfold dysonExponentialGraphCrossKernel dysonRationalGraphCrossKernel
  change Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
      Complex.exp ((δ:ℂ)*z)*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(z-v)=_
  rw [hExp]
  have hColor := dyson_exponential_branch_coefficient_color_conversion x ht a b hv
  change Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*Complex.exp ((δ:ℂ)*v)=_ at hColor
  calc
    _=(Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*Complex.exp ((δ:ℂ)*v))*
      (Complex.exp ((δ:ℂ)*(z-v))*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(z-v)) := by ring
    _=_ := by rw [hColor];ring

theorem dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonRationalGraphCrossKernel x t a GA z₁ z₂*(if (GB.path z₁.im).re < z₁.re then 0 else 1)+
          dysonExponentialGraphCrossKernel x t a b GA z₂ z₁*(if (GB.path z₂.im).re < z₂.re then 0 else 1)) := by
  by_cases h₁₂ : z₁=z₂
  · subst z₂
    simp only [dysonCovarianceGraphResidueCrossOuterKernel,gaussianTwoPoleResidueDifference,
      sub_self,mul_zero,dysonRationalGraphCrossKernel,dysonExponentialGraphCrossKernel,div_zero,zero_mul,add_zero]
  · have h := dysonCovarianceGraphResidueCrossOuterKernel_eq_left_cut_terms x GA GB t a b cL z₁ z₂
      hz₁ hz₂ h₁₂ hL₁ hL₂
    rw [h]
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let δ := (a-b)/t
    let χ₁ : ℂ := if (GB.path z₁.im).re < z₁.re then 0 else 1
    let χ₂ : ℂ := if (GB.path z₂.im).re < z₂.re then 0 else 1
    have hFa₂ : Fa z₂ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
    have hFb₁ : Fb z₁ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
    have hFb₂ : Fb z₂ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₂ hz₂
    have hColor := dyson_exponential_branch_coefficient_color_conversion x ht a b hz₂
    have hGauge : Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*z₂)=Fb z₂/Fa z₂ := by
      calc
        _=(Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb z₂)⁻¹*Complex.exp ((δ:ℂ)*z₂))*Fb z₂ := by
          field_simp [hFb₂]
        _=(Fa z₂)⁻¹*Fb z₂ := congrArg (fun w : ℂ => w*Fb z₂) hColor
        _=_ := by ring
    unfold dysonRationalGraphCrossKernel dysonExponentialGraphCrossKernel
    rw [gaussianTwoPoleGraphIntegral_swap GA (dysonStartingPolynomial x) t a z₁ z₂]
    change -(2*Real.pi*I:ℂ)*(t:ℂ)^2*gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
      (Fa z₂)⁻¹/(z₁-z₂)*(χ₁-Fb z₂/Fb z₁*χ₂)=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*((Fa z₂)⁻¹*gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂/(z₁-z₂)*χ₁+
        Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb z₁)⁻¹*Complex.exp ((δ:ℂ)*z₂)*
          gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂/(z₂-z₁)*χ₂)
    have hReorder : Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb z₁)⁻¹*Complex.exp ((δ:ℂ)*z₂)=
        (Fb z₂/Fa z₂)*(Fb z₁)⁻¹ := by rw [←hGauge];ring
    rw [hReorder]
    rw [show z₂-z₁= -(z₁-z₂) by ring]
    field_simp [hFa₂,hFb₁,sub_ne_zero.mpr h₁₂]
    ring

theorem dysonCovarianceGraphResidueCrossOuterKernel_eq_left_rational_exponential {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hB₁ : z₁.re < (GB.path z₁.im).re) (hB₂ : z₂.re < (GB.path z₂.im).re) :
    dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonRationalGraphCrossKernel x t a GA z₁ z₂+dysonExponentialGraphCrossKernel x t a b GA z₂ z₁) := by
  have h := dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cL z₁ z₂ hz₁ hz₂ hL₁ hL₂
  simpa only [if_neg (not_lt_of_ge hB₁.le),if_neg (not_lt_of_ge hB₂.le),mul_one] using h

end
end AggarwalHuang
