import AggarwalHuang.ComplexExpNegDividedDifferenceBound
import AggarwalHuang.DysonTwoSaddleGaussianFactor

/-! # The actual inverse Gaussian difference has an exact phase cancellation bound -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 800000

theorem norm_inverseGaussian_sub_le_phase_difference {n : ℕ} (x : Fin n → ℝ)
    (t a : ℝ) (z w : ℂ) (hZ : ∀ i,z ≠ (x i:ℂ)) (hW : ∀ i,w ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Φ := finiteDysonPhase t a x
    ‖(F z)⁻¹-(F w)⁻¹‖ ≤ Real.exp (-min (Φ z).re (Φ w).re)*‖Φ z-Φ w‖ := by
  intro F Φ
  have h := norm_exp_neg_sub_le_real_lower_bound
    (min_le_left (Φ z).re (Φ w).re) (min_le_right (Φ z).re (Φ w).re)
  simpa only [Φ,Complex.exp_neg,exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a z hZ,
    exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a w hW] using h

theorem norm_inverseGaussian_difference_quotient_le_phase_slope {n : ℕ} (x : Fin n → ℝ)
    (t a : ℝ) (z w : ℂ) (hZ : ∀ i,z ≠ (x i:ℂ)) (hW : ∀ i,w ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Φ := finiteDysonPhase t a x
    ‖((F z)⁻¹-(F w)⁻¹)/(z-w)‖ ≤
      Real.exp (-min (Φ z).re (Φ w).re)*‖(Φ z-Φ w)/(z-w)‖ := by
  intro F Φ
  have h := norm_inverseGaussian_sub_le_phase_difference x t a z w hZ hW
  rw [norm_div,norm_div]
  exact (div_le_div_of_nonneg_right h (norm_nonneg (z-w))).trans_eq (by ring)

end
end AggarwalHuang
