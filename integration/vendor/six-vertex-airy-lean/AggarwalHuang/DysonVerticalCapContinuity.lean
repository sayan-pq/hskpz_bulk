import AggarwalHuang.DysonVerticalAscentCap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of native vertical-cap integrals in the external pole
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 600000

theorem continuous_dyson_native_vertical_cap_external_vertical_pole {n : ℕ}
    (x : Fin n → ℝ) (t E U h c : ℝ) (hAway : ∀ i,U ≠ x i) (hSeparate : U ≠ c) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Continuous (fun y : ℝ => ((VerticalGraph.vertical U).arc 0 h).integral
      (fun z => (F z)⁻¹/(verticalLinePoint c y-z))) := by
  intro F
  have hV (u : ℝ) : Continuous (verticalLinePoint u) := by
    unfold verticalLinePoint
    fun_prop
  have hNZ (b : ℝ) : F (verticalLinePoint U b) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hAway i
    have hEq := congrArg Complex.re he
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using hEq
  have hNumerator : Continuous (fun p : ℝ × ℝ => (F (verticalLinePoint U p.2))⁻¹) :=
    (((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.comp
      ((hV U).comp continuous_snd)).inv₀ (fun p => hNZ p.2))
  have hDenominator : Continuous (fun p : ℝ × ℝ => verticalLinePoint c p.1-verticalLinePoint U p.2) :=
    ((hV c).comp continuous_fst).sub ((hV U).comp continuous_snd)
  have hDenNZ (p : ℝ × ℝ) : verticalLinePoint c p.1-verticalLinePoint U p.2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hSeparate
    have hEq := congrArg Complex.re he
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using hEq.symm
  have hCont : Continuous (fun p : ℝ × ℝ =>
      I*((F (verticalLinePoint U p.2))⁻¹/(verticalLinePoint c p.1-verticalLinePoint U p.2))) :=
    continuous_const.mul (hNumerator.div hDenominator hDenNZ)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hCont 0 h

end

end AggarwalHuang
