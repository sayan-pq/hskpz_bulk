import AggarwalHuang.DysonOneSidedOwnCutExpansion

/-! # The coupled one-sided principal terms keep their removable outer pole

The rational and exponential terms on the same arm combine into a genuine
Gaussian divided difference.  The identities below apply off the diagonal;
the original total-division expression is zero on the diagonal, whereas its
analytic extension need not be zero there.
-/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1600000

def dysonCoupledGraphCrossPrincipal {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G : VerticalGraph) (z v : ℂ) : ℂ :=
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v*
    dslope Fb v z/(Fa v*Fb z)

theorem dysonRational_add_exponential_eq_coupled_principal {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph)
    {z v : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) (hv : ∀ i,v ≠ (x i:ℂ)) (hzv : z ≠ v) :
    dysonRationalGraphCrossKernel x t a G z v+
      dysonExponentialGraphCrossKernel x t a b G v z=
        dysonCoupledGraphCrossPrincipal x t a b G z v := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hFa : Fa v ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a v hv
  have hFbz : Fb z ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z hz
  have hFbv : Fb v ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b v hv
  have hColor := dyson_exponential_branch_coefficient_color_conversion x ht a b hv
  have hGauge : Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v)=Fb v/Fa v := by
    calc
      _=(Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*(Fb v)⁻¹*
          Complex.exp ((((a-b)/t:ℝ):ℂ)*v))*Fb v := by field_simp [hFbv]
      _=(Fa v)⁻¹*Fb v := congrArg (fun w : ℂ => w*Fb v) hColor
      _=_ := by ring
  dsimp only [dysonRationalGraphCrossKernel,dysonExponentialGraphCrossKernel,
    dysonCoupledGraphCrossPrincipal]
  rw [gaussianTwoPoleGraphIntegral_swap G (dysonStartingPolynomial x) t a z v,
    dslope_of_ne _ hzv,slope_def_field]
  change (Fa v)⁻¹*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(z-v)+
      Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*(Fb z)⁻¹*
        Complex.exp ((((a-b)/t:ℝ):ℂ)*v)*
          gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v/(v-z)=
      gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v*
        ((Fb z-Fb v)/(z-v))/(Fa v*Fb z)
  have hCoeff : Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*(Fb z)⁻¹*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*v)=(Fb v/Fa v)*(Fb z)⁻¹ := by
    rw [←hGauge]
    ring
  rw [hCoeff]
  field_simp [hFa,hFbz,sub_ne_zero.mpr hzv,sub_ne_zero.mpr hzv.symm]
  ring

theorem dysonOneSidedFarOwnCutCrossExpansion_first_left {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (z v : ℂ) :
    dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b true true z v=
      if (GA.path v.im).re < v.re then
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*
          (dysonRationalGraphCrossKernel x t b GB v z-dysonRationalGraphCrossKernel x t a GA z v)
      else -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonRationalGraphCrossKernel x t a GA z v+dysonExponentialGraphCrossKernel x t a b GA v z) := by
  dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
  simp only [↓reduceIte,verticalGraphCutValue]
  split_ifs <;> ring

theorem dysonOneSidedFarOwnCutCrossExpansion_first_right {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (z v : ℂ) :
    dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b true false z v=
      if (GA.path v.im).re < v.re then
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*
          (dysonRationalGraphCrossKernel x t b GB v z+dysonExponentialGraphCrossKernel x t b a GB z v)
      else (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonExponentialGraphCrossKernel x t b a GB z v-dysonExponentialGraphCrossKernel x t a b GA v z) := by
  dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
  simp only [Bool.false_eq_true,↓reduceIte,verticalGraphCutValue]
  split_ifs <;> ring

theorem dysonOneSidedFarOwnCutCrossExpansion_second_left {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (v z : ℂ) :
    dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b false true v z=
      if (GB.path v.im).re < v.re then
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*
          (dysonExponentialGraphCrossKernel x t b a GB v z-dysonExponentialGraphCrossKernel x t a b GA z v)
      else -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonRationalGraphCrossKernel x t a GA v z+dysonExponentialGraphCrossKernel x t a b GA z v) := by
  dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
  simp only [Bool.false_eq_true,↓reduceIte,verticalGraphCutValue]
  split_ifs <;> ring

theorem dysonOneSidedFarOwnCutCrossExpansion_second_right {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (v z : ℂ) :
    dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b false false v z=
      if (GB.path v.im).re < v.re then
        (2*Real.pi*I:ℂ)*(t:ℂ)^2*
          (dysonRationalGraphCrossKernel x t b GB z v+dysonExponentialGraphCrossKernel x t b a GB v z)
      else (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (dysonRationalGraphCrossKernel x t b GB z v-dysonRationalGraphCrossKernel x t a GA v z) := by
  dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
  simp only [Bool.false_eq_true,↓reduceIte,verticalGraphCutValue]
  split_ifs <;> ring

end
end AggarwalHuang
