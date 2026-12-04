module

public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Positivity

/-! # Even moments of the Gaussian heat kernel -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- The even Gaussian moment at unit variance. -/
def standardGaussianEvenMoment (m : ℕ) : ℝ := ∫ x : ℝ, x ^ (2*m) ∂gaussianReal 0 1

theorem standardGaussianEvenMoment_nonneg (m : ℕ) : 0 ≤ standardGaussianEvenMoment m :=
  integral_nonneg fun x ↦ by rw [pow_mul]; positivity

/-- The Gaussian heat kernel's moment of order 2m scales as its variance to
the power m. -/
theorem integrable_heatKernel_mul_evenPow (m : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ heatKernel v x * x ^ (2*m)) ∧
      (∫ x, heatKernel v x * x ^ (2*m)) = (v:ℝ)^m * standardGaussianEvenMoment m := by
  let γ := gaussianReal 0 1
  let c := √(v:ℝ)
  have hV : γ.map (fun x ↦ c*x) = gaussianReal 0 v := by
    rw [show γ = gaussianReal 0 1 from rfl, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hI : Integrable (fun x : ℝ ↦ x ^ (2*m)) (gaussianReal 0 v) := by
    have hm : MemLp (id : ℝ → ℝ) ((2*m:ℕ):ℝ≥0∞) (gaussianReal 0 v) :=
      IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top _)
    exact (hm.integrable_norm_pow').mono' (continuous_id.pow _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp only [norm_pow,id_eq,le_refl])
  have hI' := hI
  rw [gaussianReal_of_var_ne_zero _ hv] at hI'
  have hD := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) (g := fun x : ℝ ↦ x ^ (2*m))).mp hI'
  refine ⟨?_ ,?_⟩
  · simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, heatKernel] using hD
  · rw [show (∫ x, heatKernel v x * x^(2*m)) = ∫ x : ℝ, x^(2*m) ∂gaussianReal 0 v by
        exact (integral_gaussianReal_eq_integral_smul hv).symm, ← hV,
      integral_map (μ := γ) (φ := fun x : ℝ ↦ c*x) (f := fun x : ℝ ↦ x^(2*m))
        (measurable_const.mul measurable_id).aemeasurable (continuous_id.pow (2*m)).aestronglyMeasurable]
    simp_rw [mul_pow, pow_mul c 2 m]
    rw [show c^2 = (v:ℝ) from Real.sq_sqrt v.coe_nonneg, integral_const_mul]
    rfl

end HalfSpaceKPZ
