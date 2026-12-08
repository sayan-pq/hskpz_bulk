import AggarwalHuang.DysonColoredEndpointLogPhaseKernel
import AggarwalHuang.DysonDescentColoredDoublePolePhaseTransfer

/-! # Exact descent slices of the colored endpoint-log kernel -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def dysonColoredEndpointLogSliceFactor {n : ℕ} (x : Fin n → ℝ) (t b E : ℝ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ z₀ : ℂ) (f j : Bool) (r : ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ r;
  dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹) /
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f z) *
    Complex.log (dysonConjugateIf f z-dysonConjugateIf j z₀)

theorem dysonColoredEndpointLogPhaseKernel_false_factor {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ z₀ : ℂ) (f j : Bool) (q r : ℝ) :
    dysonColoredEndpointLogPhaseKernel x t a b E W Z s₁ s₂ z₀ false f j (q,r) =
      -dysonColoredEndpointLogSliceFactor x t b E Z s₂ z₀ f j r *
        dysonDescentColoredTwoPolePhaseIntegrand x t a E W s₁
          (dysonConjugateIf f (positiveCurveExtension Z s₂ r))
          (dysonConjugateIf f (positiveCurveExtension Z s₂ r)) q := by
  dsimp only [dysonColoredEndpointLogPhaseKernel,dysonColoredEndpointLogSliceFactor,
    dysonDescentColoredTwoPolePhaseIntegrand]
  simp only [dysonConjugateIf,Bool.false_eq_true,if_false,div_eq_mul_inv,mul_inv_rev,pow_two]
  ring

theorem dysonColoredEndpointLogPhaseKernel_true_factor {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ z₀ : ℂ) (f j : Bool) (q r : ℝ) :
    dysonColoredEndpointLogPhaseKernel x t a b E W Z s₁ s₂ z₀ true f j (q,r) =
      -dysonColoredEndpointLogSliceFactor x t b E Z s₂ z₀ f j r *
        conj (dysonDescentColoredTwoPolePhaseIntegrand x t a E W s₁
          (conj (dysonConjugateIf f (positiveCurveExtension Z s₂ r)))
          (conj (dysonConjugateIf f (positiveCurveExtension Z s₂ r))) q) := by
  dsimp only [dysonColoredEndpointLogPhaseKernel,dysonColoredEndpointLogSliceFactor,
    dysonDescentColoredTwoPolePhaseIntegrand]
  simp only [dysonConjugateIf,if_true,gaussianInverseHeatIntegrand_dyson_conj,
    map_mul,map_neg,map_inv₀,map_sub,Complex.conj_conj,div_eq_mul_inv,mul_inv_rev,pow_two]
  ring

theorem dysonColoredEndpointLogPhaseKernel_false_slice {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ z₀ : ℂ) (f j : Bool) (r : ℝ) :
    (∫ q in Ioi (0:ℝ), dysonColoredEndpointLogPhaseKernel x t a b E W Z s₁ s₂ z₀ false f j (q,r)) =
      -dysonColoredEndpointLogSliceFactor x t b E Z s₂ z₀ f j r *
        (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t a E W s₁
          (dysonConjugateIf f (positiveCurveExtension Z s₂ r))
          (dysonConjugateIf f (positiveCurveExtension Z s₂ r)) q) := by
  simp_rw [dysonColoredEndpointLogPhaseKernel_false_factor]
  exact integral_const_mul _ _

theorem dysonColoredEndpointLogPhaseKernel_true_slice {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ z₀ : ℂ) (f j : Bool) (r : ℝ) :
    (∫ q in Ioi (0:ℝ), dysonColoredEndpointLogPhaseKernel x t a b E W Z s₁ s₂ z₀ true f j (q,r)) =
      -dysonColoredEndpointLogSliceFactor x t b E Z s₂ z₀ f j r *
        conj (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t a E W s₁
          (conj (dysonConjugateIf f (positiveCurveExtension Z s₂ r)))
          (conj (dysonConjugateIf f (positiveCurveExtension Z s₂ r))) q) := by
  simp_rw [dysonColoredEndpointLogPhaseKernel_true_factor]
  rw [integral_const_mul,integral_conj]

end
end AggarwalHuang
