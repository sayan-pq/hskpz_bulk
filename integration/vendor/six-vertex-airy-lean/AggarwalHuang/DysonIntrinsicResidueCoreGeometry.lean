import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.DysonResidueReflectedCore

/-! # The genuine radial phase core is exactly the intrinsic cutoff rectangle -/
namespace AggarwalHuang
open Set
noncomputable section
set_option maxHeartbeats 700000

theorem dyson_radial_phase_le_iff_mem_cutoff {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (u : ℝ) {v P : ℝ} (hv : 0 < v) (hP : 0 < P) (q : ℝ) :
    ‖dysonSaddleHessian x u v‖*q^2/2 ≤ (P^2)⁻¹ ↔
      q ∈ Icc (-dysonResidueRadialCutoff x u v P) (dysonResidueRadialCutoff x u v P) := by
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  constructor
  · intro hq
    have hMul : ‖dysonSaddleHessian x u v‖*q^2 ≤
        ‖dysonSaddleHessian x u v‖*(dysonResidueRadialCutoff x u v P)^2 := by linarith only [hq,hScale]
    have hSq : q^2 ≤ (dysonResidueRadialCutoff x u v P)^2 := by
      by_contra hNot
      exact (not_lt_of_ge hMul) (mul_lt_mul_of_pos_left (lt_of_not_ge hNot) hH)
    have hAbs : |q| ≤ dysonResidueRadialCutoff x u v P :=
      (sq_le_sq₀ (abs_nonneg q) hr.le).mp (by simpa only [sq_abs] using hSq)
    exact abs_le.mp hAbs
  · intro hq
    have hSq : q^2 ≤ (dysonResidueRadialCutoff x u v P)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q) hr.le).mpr (abs_le.mpr hq)
    have hMul := mul_le_mul_of_nonneg_left hSq hH.le
    linarith only [hMul,hScale]

theorem dysonRadialPhaseCoreRegion_eq_cutoff_box {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (u₁ u₂ : ℝ) {v₁ v₂ P : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hP : 0 < P) :
    dysonRadialPhaseCoreRegion x u₁ v₁ u₂ v₂ P=
      Icc (-dysonResidueRadialCutoff x u₁ v₁ P) (dysonResidueRadialCutoff x u₁ v₁ P) ×ˢ
      Icc (-dysonResidueRadialCutoff x u₂ v₂ P) (dysonResidueRadialCutoff x u₂ v₂ P) := by
  ext p
  exact and_congr (dyson_radial_phase_le_iff_mem_cutoff x u₁ hv₁ hP p.1)
    (dyson_radial_phase_le_iff_mem_cutoff x u₂ hv₂ hP p.2)

end
end AggarwalHuang
