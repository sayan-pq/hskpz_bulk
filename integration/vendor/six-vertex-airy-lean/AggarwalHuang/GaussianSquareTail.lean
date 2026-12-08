import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lower tail for the norm of independent standard Gaussian coordinates
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The Laplace transform of the square of one standard Gaussian. -/
theorem integral_exp_neg_mul_sq_gaussianReal (s : ℝ) (hs : 0 ≤ s) :
    ∫ x : ℝ, exp (-s * x ^ 2) ∂(gaussianReal 0 1) =
      (√(1 + 2 * s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul,
    mul_assoc, ← exp_add]
  have hexp (x : ℝ) : -(x ^ 2) / 2 + -s * x ^ 2 = -(s + 1 / 2) * x ^ 2 := by ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.mpr (by positivity)), ← Real.sqrt_inv (1 + 2 * s)]
  congr 1
  have hπ := Real.pi_pos
  have h : 0 < s + 1 / 2 := by linarith
  field_simp
  ring

/-- An explicit lower-tail bound for the sum of independent Gaussian squares. -/
theorem gaussian_sum_sq_lower_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    μ {ω | (∑ i, X i ω ^ 2) ≤ (23 / 25 : ℝ) * Fintype.card ι} ≤
      ENNReal.ofReal (exp (-(Fintype.card ι : ℝ) / 1000)) := by
  classical
  letI : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let sqX : ι → Ω → ℝ := fun i ω => X i ω ^ 2
  let Z : Ω → ℝ := ∑ i, sqX i
  have hZ (ω : Ω) : Z ω = ∑ i, X i ω ^ 2 := by simp [Z, sqX, Finset.sum_apply]
  have hsq : ∀ i, Measurable (sqX i) := fun i => (hm i).pow_const 2
  have hms : Measurable Z := by
    rw [show Z = fun ω => ∑ i, X i ω ^ 2 from funext hZ]
    exact Finset.measurable_sum _ (fun i _ => hsq i)
  have h_int : Integrable (fun ω => exp (-(1 / 20 : ℝ) * Z ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((hms.const_mul _).exp.aestronglyMeasurable)
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_zero, exp_le_exp, hZ]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h_ind_sq : iIndepFun sqX μ := by
    change iIndepFun (fun i => (fun x : ℝ => x ^ 2) ∘ X i) μ
    exact hind.comp (fun (_ : ι) (x : ℝ) => x ^ 2) (fun _ => measurable_id.pow_const 2)
  have h1 (i : ι) : mgf (sqX i) μ (-(1 / 20 : ℝ)) = exp (-(log (11 / 10)) / 2) := by
    unfold mgf
    change ∫ ω, exp (-(1 / 20 : ℝ) * X i ω ^ 2) ∂μ = _
    have hf : Measurable (fun x : ℝ => exp (-(1 / 20 : ℝ) * x ^ 2)) := by fun_prop
    rw [← integral_map (hm i).aemeasurable hf.aestronglyMeasurable, hlaw i,
      integral_exp_neg_mul_sq_gaussianReal _ (by norm_num)]
    have he : exp (-(log (11 / 10)) / 2) = (√(11 / 10))⁻¹ := by
      rw [neg_div, exp_neg, Real.sqrt_eq_rpow]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
      congr 1
      ring
    rw [he]
    norm_num
  have hmgf : mgf Z μ (-(1 / 20 : ℝ)) =
      exp (-(log (11 / 10)) / 2 * Fintype.card ι) := by
    rw [show Z = ∑ i ∈ Finset.univ, sqX i from rfl, h_ind_sq.mgf_sum hsq]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    congr 1
    ring
  have hlog : (2 / 21 : ℝ) ≤ log (11 / 10) := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num) using 1 <;> norm_num
  have hb := measure_le_le_exp_mul_mgf ((23 / 25 : ℝ) * Fintype.card ι)
    (show -(1 / 20 : ℝ) ≤ 0 by norm_num) h_int
  rw [hmgf, ← Real.exp_add] at hb
  have hr : μ.real {ω | (∑ i, X i ω ^ 2) ≤ (23 / 25 : ℝ) * Fintype.card ι} ≤
      exp (-(Fintype.card ι : ℝ) / 1000) := by
    simp_rw [hZ] at hb
    apply hb.trans
    rw [Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hr

end
end AggarwalHuang
