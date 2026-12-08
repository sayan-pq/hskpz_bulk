import AggarwalHuang.StieltjesDerivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The continuous Poisson trace of a Stieltjes transform
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- The real Poisson integral in coordinates based at the evaluation point. -/
def poissonStieltjesTrace (ρ : ℝ → ℝ) (z : ℂ) : ℝ :=
  ∫ u : ℝ, ρ (z.re+z.im*u)*(1+u^2)⁻¹

theorem continuous_poissonStieltjesTrace {ρ : ℝ → ℝ} {B : ℝ}
    (hρ : Continuous ρ) (hB : ∀ x, ‖ρ x‖ ≤ B) : Continuous (poissonStieltjesTrace ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => B*(1+u^2)⁻¹) ?_ ?_ ?_ ?_
  · apply Eventually.of_forall
    intro w
    have h : Continuous (fun u : ℝ => ρ (w.re+w.im*u)*(1+u^2)⁻¹) :=
      (hρ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        ((continuous_const.add (continuous_id.pow 2)).inv₀ fun u => by
          change (1 + u ^ 2 : ℝ) ≠ 0
          positivity)
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun w => ae_of_all _ fun u => by
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+u^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  · exact integrable_inv_one_add_sq.const_mul _
  · refine ae_of_all _ (fun u => ?_)
    exact ((hρ.comp (Complex.continuous_re.add (Complex.continuous_im.mul continuous_const))).mul
      continuous_const).continuousAt.tendsto

theorem poissonStieltjesTrace_ofReal (ρ : ℝ → ℝ) (x : ℝ) :
    poissonStieltjesTrace ρ (x:ℂ) = ρ x*Real.pi := by
  simp only [poissonStieltjesTrace,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    integral_const_mul,integral_univ_inv_one_add_sq]

theorem poissonStieltjesTrace_eq_im_transform
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hPos : ∀ x, 0 ≤ ρ x)
    [IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (ρ x)))]
    {z : ℂ} (hz : 0 < z.im) :
    poissonStieltjesTrace ρ z =
      (stieltjesTransform (volume.withDensity (fun x : ℝ => ENNReal.ofReal (ρ x))) z).im := by
  let Q (x : ℝ) := (stieltjesQuadraticDenominator z x)⁻¹
  rw [stieltjesTransform_im _ hz,integral_withDensity_eq_integral_toReal_smul
    hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hPos _),smul_eq_mul]
  have hAdd := integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun x => ρ x*Q x) z.re
  have hMul := Measure.integral_comp_mul_left (fun x : ℝ => ρ (z.re+x)*Q (z.re+x)) z.im
  change (∫ u : ℝ, ρ (z.re+z.im*u)*Q (z.re+z.im*u)) = |z.im⁻¹| •
    ∫ x : ℝ, ρ (z.re+x)*Q (z.re+x) at hMul
  rw [hAdd,abs_of_pos (inv_pos.mpr hz),smul_eq_mul] at hMul
  have hQ (u : ℝ) : ρ (z.re+z.im*u)*(1+u^2)⁻¹ =
      z.im^2 * (ρ (z.re+z.im*u)*Q (z.re+z.im*u)) := by
    unfold Q stieltjesQuadraticDenominator
    have ha : (z.re+z.im*u-z.re)^2+z.im^2 = (1+u^2)*z.im^2 := by ring
    rw [ha,mul_inv_rev]
    field_simp [hz.ne']
  unfold poissonStieltjesTrace
  simp_rw [hQ,integral_const_mul]
  change z.im^2*(∫ u : ℝ, ρ (z.re+z.im*u)*Q (z.re+z.im*u)) =
    z.im*∫ x : ℝ, ρ x*Q x
  rw [hMul,← mul_assoc,pow_two,mul_assoc z.im z.im, mul_inv_cancel₀ hz.ne',mul_one]

end

end AggarwalHuang
