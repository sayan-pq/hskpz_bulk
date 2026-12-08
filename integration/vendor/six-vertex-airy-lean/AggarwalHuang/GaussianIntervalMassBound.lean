import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A uniform Gaussian interval mass bound -/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem gaussianPDFReal_le_normalizer (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem gaussianReal_real_Ioc_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ v).real (Ioc a b) ≤ (b-a)*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
  rw [measureReal_def,gaussianReal_apply_eq_integral μ hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg μ v x))]
  have hConst : IntegrableOn (fun _ : ℝ => (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine (setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn hConst
    measurableSet_Ioc (fun x _ => gaussianPDFReal_le_normalizer μ v x)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]

theorem gaussianReal_real_Ioc_le_inv_sqrt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ v).real (Ioc a b) ≤ (b-a)*(Real.sqrt (v:ℝ))⁻¹ := by
  refine (gaussianReal_real_Ioc_le μ hv hab).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  have hV : (0:ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hS : 0 < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hV
  have hSS : Real.sqrt (v:ℝ) ≤ Real.sqrt (2*Real.pi*(v:ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hPi := Real.pi_gt_three
    nlinarith
  exact inv_anti₀ hS hSS

end
end AggarwalHuang
