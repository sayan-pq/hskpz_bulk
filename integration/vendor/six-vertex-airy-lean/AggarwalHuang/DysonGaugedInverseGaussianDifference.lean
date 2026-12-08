import AggarwalHuang.DysonInverseGaussianPhaseDifference

/-! # The critical Gaussian gauge cancels exactly in the phase divided difference -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 900000

theorem gauged_inverseGaussian_difference_eq_phase_exp_difference {n : ℕ} (x : Fin n → ℝ)
    (t a : ℝ) (s z w q p : ℂ) (hS : ∀ i,s ≠ (x i:ℂ))
    (hZ : ∀ i,z ≠ (x i:ℂ)) (hW : ∀ i,w ≠ (x i:ℂ))
    (hQ : finiteDysonPhase t a x z=finiteDysonPhase t a x s+q)
    (hP : finiteDysonPhase t a x w=finiteDysonPhase t a x s+p) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    F s*((F z)⁻¹-(F w)⁻¹)=Complex.exp (-q)-Complex.exp (-p) := by
  intro F
  have hRz : F s/F z=Complex.exp (-q) := by
    dsimp only [F]
    rw [←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a s hS,
      ←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a z hZ,←Complex.exp_sub,hQ]
    congr 1
    ring
  have hRw : F s/F w=Complex.exp (-p) := by
    dsimp only [F]
    rw [←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a s hS,
      ←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t a w hW,←Complex.exp_sub,hP]
    congr 1
    ring
  rw [show F s*((F z)⁻¹-(F w)⁻¹)=F s/F z-F s/F w by ring,hRz,hRw]

theorem norm_gauged_inverseGaussian_difference_quotient_le_phase_slope {n : ℕ} (x : Fin n → ℝ)
    (t a : ℝ) (s z w q p : ℂ) (hS : ∀ i,s ≠ (x i:ℂ))
    (hZ : ∀ i,z ≠ (x i:ℂ)) (hW : ∀ i,w ≠ (x i:ℂ))
    (hQ : finiteDysonPhase t a x z=finiteDysonPhase t a x s+q)
    (hP : finiteDysonPhase t a x w=finiteDysonPhase t a x s+p) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    ‖F s*((F z)⁻¹-(F w)⁻¹)/(z-w)‖ ≤
      Real.exp (-min q.re p.re)*‖(q-p)/(z-w)‖ := by
  intro F
  dsimp only [F]
  rw [gauged_inverseGaussian_difference_eq_phase_exp_difference x t a s z w q p hS hZ hW hQ hP,
    norm_div,norm_div]
  have h := norm_exp_neg_sub_le_real_lower_bound (min_le_left q.re p.re) (min_le_right q.re p.re)
  exact (div_le_div_of_nonneg_right h (norm_nonneg (z-w))).trans_eq (by ring)

end
end AggarwalHuang
