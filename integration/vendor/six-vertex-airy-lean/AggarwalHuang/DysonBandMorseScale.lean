import AggarwalHuang.DysonHalfPhaseMorseScale
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A universal Gaussian Morse scale throughout a half-integer phase band

The distance from an integer multiple of π remains at least one across
the closed band of width one. The actual phase defect controls this
distance by the saddle Hessian, giving the same scale constant as at
an exact half-integer phase.
-/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem one_le_abs_sub_integer_pi_of_half_phaseBand {θ : ℝ} (k c : ℕ)
    (hBand : |θ-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    1 ≤ |θ-Real.pi*(c:ℝ)| := by
  have hGap : (1/2:ℝ) ≤ |(k:ℝ)+1/2-(c:ℝ)| := by
    rcases le_or_gt c k with h|h
    · have hC : (c:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hC])]
      linarith only [hC]
    · have hC : (k:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hC])]
      linarith only [hC]
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  have hTriangle := abs_sub_le (Real.pi*((k:ℝ)+1/2)) θ (Real.pi*(c:ℝ))
  rw [←mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hTriangle
  have hBand' : |Real.pi*((k:ℝ)+1/2)-θ| ≤ 1/2 := by
    rwa [abs_sub_comm]
  nlinarith only [hTriangle,hPiGap,hBand',Real.pi_gt_three]

theorem phaseBand_morse_scale_of_defect_bound {n : ℕ} (x : Fin n → ℝ)
    (t u v : ℝ) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hDefect : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*(gueCountAbove u x:ℝ)-
      (v^2/3)*(dysonSaddleHessian x u v).im| ≤ 4*v^2*(dysonSaddleHessian x u v).re) :
    1 ≤ 5*v^2*‖dysonSaddleHessian x u v‖ := by
  let H := dysonSaddleHessian x u v
  let A := (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
    Real.pi*(gueCountAbove u x:ℝ)
  have hA : |A| ≤ 4*v^2*H.re+(v^2/3)*|H.im| := by
    have h := abs_add_le (A-(v^2/3)*H.im) ((v^2/3)*H.im)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v^2/3)] at h
    exact h.trans (add_le_add_left hDefect _)
  have hNorm : |A| ≤ 5*v^2*‖H‖ := by
    have hR := mul_le_mul_of_nonneg_left (Complex.re_le_norm H) (show 0 ≤ 4*v^2 by positivity)
    have hI := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm H) (show 0 ≤ v^2/3 by positivity)
    have hV : 0 ≤ v^2*‖H‖ := by positivity
    nlinarith only [hA,hR,hI,hV]
  exact (one_le_abs_sub_integer_pi_of_half_phaseBand k (gueCountAbove u x) hBand).trans hNorm

/-- The actual Hessian scale lower bound holds throughout the closed
half-integer phase band, with the original constant five. -/
theorem one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    1 ≤ 5*v^2*‖dysonSaddleHessian x u v‖ :=
  phaseBand_morse_scale_of_defect_bound x t u v k hBand
    (abs_dysonSaddlePhase_hessian_defect_le x ht hv)

theorem one_div_le_dysonSaddleMorse_phase_radius_of_phaseBand {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    1/(10*(1600:ℝ)^2) ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 := by
  have h := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand
  norm_num only [div_pow,show (1600:ℝ)^2=2560000 by norm_num]
  nlinarith only [h]

/-- The actual mass equation also bounds the phase radius from above
by the particle count at the same universal chart scale. -/
theorem dysonSaddleMorse_phase_radius_bounds_of_phaseBand {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    1/(10*(1600:ℝ)^2) ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 ∧
      ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 ≤ (n:ℝ)/(1600:ℝ)^2 := by
  refine ⟨one_div_le_dysonSaddleMorse_phase_radius_of_phaseBand x ht hv k hBand,?_⟩
  have h := sq_height_mul_norm_dysonSaddleHessian_le_two_count x ht hv hMass
  norm_num only [div_pow,show (1600:ℝ)^2=2560000 by norm_num]
  nlinarith only [h]

end
end AggarwalHuang
