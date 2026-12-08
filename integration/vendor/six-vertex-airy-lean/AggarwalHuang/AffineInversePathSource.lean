import AggarwalHuang.DysonMorseOwnLeftEndpoint

/-! # An inverse-chart straight path remains in the actual chart source -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem affine_inverse_path_mem_source_of_closedBall
    (G : OpenPartialHomeomorph ℂ ℂ) {R : ℝ}
    (hTarget : Metric.closedBall (0:ℂ) R ⊆ G.target) {ζ₀ ζ₁ : ℂ}
    (hζ₀ : ‖ζ₀‖ ≤ R) (hζ₁ : ‖ζ₁‖ ≤ R) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    G.symm (((1-q:ℝ):ℂ)*ζ₀+(q:ℂ)*ζ₁) ∈ G.source := by
  apply G.map_target
  apply hTarget
  rw [Metric.mem_closedBall,dist_zero_right]
  calc
    _ ≤ ‖((1-q:ℝ):ℂ)*ζ₀‖+‖(q:ℂ)*ζ₁‖ := norm_add_le _ _
    _ = (1-q)*‖ζ₀‖+q*‖ζ₁‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1]
    _ ≤ (1-q)*R+q*R := add_le_add (mul_le_mul_of_nonneg_left hζ₀ (sub_nonneg.mpr hq.2))
      (mul_le_mul_of_nonneg_left hζ₁ hq.1)
    _ = R := by ring

end
end AggarwalHuang
