import AggarwalHuang.StieltjesSubordinationModulus
import AggarwalHuang.StieltjesSubordinationHalfSlope

/-!
# Strict characteristic stability at a positive boundary height

At an upper-half-plane point with real characteristic, the real part
of the characteristic derivative is a strictly positive quartic
resolvent integral.  No compact support assumption is needed.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem integrable_stieltjesQuadraticDenominator_inv_sq
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ => ((stieltjesQuadraticDenominator w x)⁻¹)^2) μ := by
  have h := (integrable_stieltjesPowerIntegrand μ 4 hw).norm
  have hEq (x : ℝ) : ‖stieltjesPowerIntegrand 4 w x‖ =
      ((stieltjesQuadraticDenominator w x)⁻¹)^2 := by
    rw [stieltjesPowerIntegrand,norm_pow,show (4:ℕ)=2*2 from rfl,pow_mul,
      norm_stieltjes_resolvent_sq]
  simpa only [hEq] using h

/-- A nonzero finite source gives a strictly positive characteristic
derivative at every positive-height point with real characteristic. -/
theorem re_stieltjesCharacteristic_derivative_pos_of_real
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.im)
    (hReal : (stieltjesCharacteristic μ τ w).im = 0) :
    0 < (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w).re := by
  have hEq := stieltjes_integral_inv_denominator_eq_of_real_characteristic μ hw hτ hReal
  rw [re_one_sub_stieltjesInverseSquareIntegral μ hw hτ hEq]
  have hPos (x : ℝ) : 0 < ((stieltjesQuadraticDenominator w x)⁻¹)^2 := by
    apply pow_pos
    apply inv_pos.mpr
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hw 2)
  have hSupp : Function.support (fun x : ℝ => ((stieltjesQuadraticDenominator w x)⁻¹)^2) =
      (univ : Set ℝ) := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (hPos x).ne'
  have hIntegral : 0 < ∫ x : ℝ, ((stieltjesQuadraticDenominator w x)⁻¹)^2 ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hPos x).le)
      (integrable_stieltjesQuadraticDenominator_inv_sq μ hw)).mpr
    rw [hSupp]
    exact Measure.measure_univ_pos.mpr hμ
  exact mul_pos (mul_pos (mul_pos (by norm_num) hτ) (pow_pos hw 2)) hIntegral

theorem continuousAt_stieltjesInverseSquareIntegral
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    ContinuousAt (stieltjesInverseSquareIntegral μ) w := by
  simpa only [stieltjesInverseSquareIntegral,stieltjesPowerIntegral,stieltjesPowerIntegrand] using!
    (hasDerivAt_stieltjesPowerIntegral μ 1 hw).continuousAt

/-- The derivative denominator cannot vanish at a real observation
whose actual subordination point has positive height. -/
theorem stieltjesSubordination_boundary_derivative_denominator_ne_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (E : ℝ)
    (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im) :
    1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτ (E:ℂ)) ≠ 0 := by
  have hReal : (stieltjesCharacteristic μ τ (stieltjesSubordination μ hμ hτ (E:ℂ))).im=0 := by
    rw [stieltjesCharacteristic_subordination_eq μ hμ hτ (by simp),Complex.ofReal_im]
  have h := re_stieltjesCharacteristic_derivative_pos_of_real μ hμ hτ hPos hReal
  intro hZero
  rw [hZero,Complex.zero_re] at h
  exact (lt_irrefl 0 h)

end
end AggarwalHuang
