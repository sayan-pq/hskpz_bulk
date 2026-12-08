import AggarwalHuang.HermiteComplexMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian integrability for the Mehler series
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

noncomputable section

private theorem integrable_exp_sq_add_abs_gaussian {r : ℝ} (hr : r < 1) (d : ℝ) :
    Integrable (fun z : ℝ => Real.exp (r*z^2/2+d*|z|)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  let b := (1-r)/4
  have hb : 0 < b := by dsimp only [b]; linarith only [hr]
  have hI := ((integrable_exp_neg_mul_sq hb).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (d^2/(4*b))))
  refine hI.mono' (by
    apply Measurable.aestronglyMeasurable
    exact (measurable_gaussianPDF _ _).ennreal_toReal.smul (by fun_prop)) ?_
  filter_upwards with z
  have hY : d*|z| ≤ b*z^2 + d^2/(4*b) := by
    have hSq := sq_nonneg (2*b*|z|-d)
    rw [show (2*b*|z|-d)^2 = 4*b^2*|z|^2 - 4*b*d*|z|+d^2 by ring, sq_abs] at hSq
    have hExp : (b*z^2 + d^2/(4*b))*(4*b) = (b*z^2)*(4*b)+d^2 := by
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    have hLe : (d*|z|)*(4*b) ≤ (b*z^2 + d^2/(4*b))*(4*b) := by
      rw [hExp]
      nlinarith only [hSq]
    exact (mul_le_mul_iff_left₀ (show 0 < 4*b by positivity)).mp hLe
  have hExp : -(z^2/2)+(r*z^2/2+d*|z|) ≤ d^2/(4*b)-b*z^2 := by
    dsimp only [b] at hY ⊢
    nlinarith only [hY]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    smul_eq_mul,Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [hExp]

/-- The Gaussian moments in the Mehler exponential have an integrable
absolute-sum bound whenever the correlation lies inside the unit disk. -/
theorem integrable_mehler_absolute_series {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      Real.exp ‖(ρ:ℂ)*((x:ℂ)+I*(z.1:ℂ))*((y:ℂ)+I*(z.2:ℂ))‖)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let r := |ρ|
  let a := |y|
  let b := |x|
  have hI :=
    ((integrable_exp_sq_add_abs_gaussian hρ (r*a)).mul_prod
      (integrable_exp_sq_add_abs_gaussian hρ (r*b))).const_mul (Real.exp (r*a*b))
  refine hI.mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,Real.abs_exp]
  have hX : ‖(x:ℂ)+I*(z.1:ℂ)‖ ≤ b+|z.1| := by
    simpa only [b,Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
      norm_add_le (x:ℂ) (I*(z.1:ℂ))
  have hY : ‖(y:ℂ)+I*(z.2:ℂ)‖ ≤ a+|z.2| := by
    simpa only [a,Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
      norm_add_le (y:ℂ) (I*(z.2:ℂ))
  have hZ : |z.1| *|z.2| ≤ (z.1^2+z.2^2)/2 := by
    have h := sq_nonneg (|z.1|-|z.2|)
    rw [show (|z.1|-|z.2|)^2 = |z.1|^2+|z.2|^2-2*|z.1| *|z.2| by ring,sq_abs,sq_abs] at h
    linarith only [h]
  rw [show Real.exp (r*a*b) *
      (Real.exp (r*z.1^2/2+r*a*|z.1|)*Real.exp (r*z.2^2/2+r*b*|z.2|)) =
      Real.exp (r*a*b+(r*z.1^2/2+r*a*|z.1|)+(r*z.2^2/2+r*b*|z.2|)) by
    simp only [Real.exp_add,mul_assoc]]
  apply Real.exp_le_exp.mpr
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change r*‖(x:ℂ)+I*(z.1:ℂ)‖*‖(y:ℂ)+I*(z.2:ℂ)‖ ≤ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hX (abs_nonneg _)) hY (norm_nonneg _)
    (by dsimp only [r,b]; positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left hZ (abs_nonneg ρ)
  nlinarith only [h]

end

end AggarwalHuang
