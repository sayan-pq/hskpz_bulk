import AggarwalHuang.DysonPhaseAscentHeight

/-! # A fixed imaginary phase gives uniform thinness wherever the real coordinate is far away -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1600000

theorem im_le_one_of_phase_im_fixed_and_abs_re_far {n : ℕ}
    (x : Fin n → ℝ) {t E θ : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 ≤ w.im)
    (hPhase : (finiteDysonPhase t E x w).im=θ)
    (hFar : |E|+t*((n:ℝ)*Real.pi+|θ|)+1 ≤ |w.re|) : w.im ≤ 1 := by
  let C := t*((n:ℝ)*Real.pi+|θ|)
  have hC : 0 ≤ C := by dsimp only [C];positivity
  by_cases hLeft : w.re ≤ 0
  · rw [abs_of_nonpos hLeft] at hFar
    have hD : C+1 ≤ E-w.re := by linarith only [hFar,neg_le_abs E]
    have hd : 0 < E-w.re := by linarith only [hD,hC]
    have h := im_le_time_mul_count_pi_sub_phase_im_div_sub_re_left x ht (sub_pos.mp hd) hPhase
    have hNum : t*((n:ℝ)*Real.pi-θ) ≤ C :=
      mul_le_mul_of_nonneg_left (by linarith only [neg_le_abs θ]) ht.le
    exact h.trans ((div_le_one hd).mpr (by linarith only [hNum,hD]))
  · rw [abs_of_nonneg (lt_of_not_ge hLeft).le] at hFar
    have hD : C+1 ≤ w.re-E := by linarith only [hFar,le_abs_self E]
    have hd : 0 < w.re-E := by linarith only [hD,hC]
    have h := im_le_time_mul_phase_im_div_re_sub_right x ht hw (sub_pos.mp hd) hPhase
    have hNum : t*θ ≤ C := mul_le_mul_of_nonneg_left
      ((le_abs_self θ).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le))) ht.le
    exact h.trans ((div_le_one hd).mpr (by linarith only [hNum,hD]))

end
end AggarwalHuang
