import AggarwalHuang.VerticalContourIntegrationByParts

/-! # An explicit polynomial growth majorant for the Gaussian derivative numerator -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1800000

def polynomialCoeffNormSum (p : Polynomial ℂ) : ℝ := ∑ i ∈ p.support,‖p.coeff i‖

theorem polynomialCoeffNormSum_nonneg (p : Polynomial ℂ) : 0 ≤ polynomialCoeffNormSum p := by
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem norm_polynomial_eval_le_coeff_norm_sum (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ polynomialCoeffNormSum p*(1+‖z‖)^p.natDegree := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  calc
    ‖∑ i ∈ p.support,p.coeff i*z^i‖ ≤ ∑ i ∈ p.support,‖p.coeff i*z^i‖ := norm_sum_le _ _
    _ = ∑ i ∈ p.support,‖p.coeff i‖*‖z‖^i := by simp only [norm_mul,norm_pow]
    _ ≤ ∑ i ∈ p.support,‖p.coeff i‖*(1+‖z‖)^p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      have hBase := pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) i
      have hDegree := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
        (p.le_natDegree_of_mem_supp i hi)
      exact mul_le_mul_of_nonneg_left (hBase.trans hDegree) (norm_nonneg _)
    _ = _ := by simp only [polynomialCoeffNormSum,Finset.sum_mul]

end
end AggarwalHuang
