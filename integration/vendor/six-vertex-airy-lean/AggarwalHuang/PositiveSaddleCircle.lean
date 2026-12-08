import AggarwalHuang.DysonCircularEnclosingContour
import AggarwalHuang.VerticalGraphEntire

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_positiveSaddle_circle_coordinates (u v : ℝ) (hv : 0<v) :
    ∃ r α : ℝ,r=‖(u:ℂ)+(v:ℂ)*I‖ ∧ α∈Ioo 0 Real.pi ∧ u=r*Real.cos α ∧ v=r*Real.sin α := by
  let s := verticalLinePoint u v
  let r := ‖s‖
  let α := Complex.arg s
  have hIm : 0<s.im := by simpa only [s,verticalLinePoint_im] using hv
  have hαZero : α≠0 := fun h => hIm.ne' (Complex.arg_eq_zero_iff.mp h).2
  have hα : α∈Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hIm.le) hαZero.symm,
      Complex.arg_lt_pi_iff.mpr (Or.inr hIm.ne')⟩
  have hCircle : circleMap (0:ℂ) r α=s := by
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I s
  refine ⟨r,α,rfl,hα,?_,?_⟩
  · have h := congrArg Complex.re hCircle
    rw [re_circleMap_zero,verticalLinePoint_re] at h
    exact h.symm
  · have h := congrArg Complex.im hCircle
    rw [im_circleMap_zero,verticalLinePoint_im] at h
    exact h.symm

end
end AggarwalHuang
