import Mathlib.Analysis.Complex.Basic

/-! # Reflected native Cauchy velocities cancel their leading far-field term -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

theorem norm_sub_conj_eq_two_mul_abs_im (z : ℂ) : ‖z-conj z‖=2*|z.im| := by
  rw [Complex.sub_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul]
  norm_num

theorem norm_weighted_reflected_resolvent_le {w z V : ℂ} {D : ℝ}
    (hD : 0 < D) (hz : 0 ≤ z.im) (hOrd : D ≤ ‖w-z‖) (hRef : D ≤ ‖w-conj z‖) :
    ‖V/(w-z)-conj V/(w-conj z)‖ ≤ 2*|V.im|/D+2*z.im*‖V‖/D^2 := by
  have hNZ : w-z ≠ 0 := norm_pos_iff.mp (hD.trans_le hOrd)
  have hNC : w-conj z ≠ 0 := norm_pos_iff.mp (hD.trans_le hRef)
  have hId : V/(w-z)-conj V/(w-conj z)=
      (V-conj V)/(w-z)+conj V*(z-conj z)/((w-z)*(w-conj z)) := by
    field_simp [hNZ,hNC]
    ring
  rw [hId]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_div,norm_sub_conj_eq_two_mul_abs_im]
    exact div_le_div_of_nonneg_left (by positivity) hD hOrd
  · rw [norm_div,norm_mul,Complex.norm_conj,norm_sub_conj_eq_two_mul_abs_im,abs_of_nonneg hz,norm_mul]
    have hDen : D^2 ≤ ‖w-z‖*‖w-conj z‖ := by
      rw [pow_two]
      exact mul_le_mul hOrd hRef hD.le (norm_nonneg _)
    exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD) hDen).trans_eq (by ring)

end
end AggarwalHuang
