import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-! # Every compact subset of the upper half-plane lies inside a tangent disk -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 800000

theorem IsCompact.exists_upper_tangent_ball {K : Set ℂ} (hK : IsCompact K)
    (hUpper : ∀ z ∈ K,0 < z.im) :
    ∃ R : ℝ,0 < R ∧ K ⊆ Metric.ball ((R:ℂ)*I) R := by
  rcases K.eq_empty_or_nonempty with hEmpty|hNonempty
  · exact ⟨1,by norm_num,by simp only [hEmpty,empty_subset]⟩
  obtain ⟨z₀,hz₀,hMin⟩ := hK.exists_isMinOn hNonempty Complex.continuous_im.continuousOn
  have hε : 0 < z₀.im := hUpper z₀ hz₀
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R := (B^2+1)/(2*z₀.im)+1
  have hDen : 0 < 2*z₀.im := by positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hBudget : B^2 < 2*R*z₀.im := by
    have hE : ((B^2+1)/(2*z₀.im))*(2*z₀.im)=B^2+1 := div_mul_cancel₀ _ hDen.ne'
    dsimp only [R]
    nlinarith only [hE,hε]
  refine ⟨R,hR,?_⟩
  intro z hz
  have hHeight : z₀.im ≤ z.im := hMin hz
  have hNorm : ‖z‖ ≤ B := by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hB z hz
  have hB0 : 0 ≤ B := (norm_nonneg z).trans hNorm
  have hNormSq : ‖z‖^2 ≤ B^2 := (sq_le_sq₀ (norm_nonneg _) hB0).mpr hNorm
  have hSq : ‖z-(R:ℂ)*I‖^2=‖z‖^2-2*R*z.im+R^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero]
    ring
  have hLess : ‖z-(R:ℂ)*I‖^2 < R^2 := by
    have hProd := mul_le_mul_of_nonneg_left hHeight (by positivity : 0 ≤ 2*R)
    nlinarith only [hSq,hNormSq,hBudget,hProd]
  rw [Metric.mem_ball, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hLess

end
end AggarwalHuang
