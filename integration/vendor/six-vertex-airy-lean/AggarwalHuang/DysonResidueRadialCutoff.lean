import AggarwalHuang.DysonGeneralSaddleLinearization

/-! # Intrinsic radial cutoffs with a prescribed positive phase -/
namespace AggarwalHuang
noncomputable section

def dysonResidueRadialCutoff {n : ℕ} (x : Fin n → ℝ) (u v P : ℝ) : ℝ :=
  Real.sqrt (2*(P^2)⁻¹/‖dysonSaddleHessian x u v‖)

theorem dysonResidueRadialCutoff_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (u : ℝ) {v P : ℝ} (hv : 0 < v) (hP : 0 < P) :
    0 < dysonResidueRadialCutoff x u v P ∧
      ‖dysonSaddleHessian x u v‖*(dysonResidueRadialCutoff x u v P)^2/2 = (P^2)⁻¹ := by
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hPos : 0 < 2*(P^2)⁻¹/‖dysonSaddleHessian x u v‖ := by positivity
  refine ⟨Real.sqrt_pos.mpr hPos,?_⟩
  unfold dysonResidueRadialCutoff
  rw [Real.sq_sqrt hPos.le]
  field_simp

end
end AggarwalHuang
