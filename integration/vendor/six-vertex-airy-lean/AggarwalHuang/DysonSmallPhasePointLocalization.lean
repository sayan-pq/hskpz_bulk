import AggarwalHuang.DysonBandSmallPhaseMorseFiber
import AggarwalHuang.DysonBandMorseScale
import AggarwalHuang.DysonMorseInverseBounds

/-! # Source data place every small signed-phase point in a much smaller saddle ball -/

namespace AggarwalHuang
open Set Complex
noncomputable section

theorem dyson_small_phase_point_norm_sub_saddle_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P σ q : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqP : q ≤ (P^2)⁻¹)
    {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    ‖z-stieltjesSpectralPoint u v‖ ≤ v/12800 := by
  let s := stieltjesSpectralPoint u v
  let H := dysonSaddleHessian x u v
  let C := dysonSaddleMorseCoordinate x t u v
  have hP0 : 0 < P := by linarith only [hP]
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u v) x s).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := lt_of_le_of_lt hBand (by norm_num)
  have hRadius := one_div_le_dysonSaddleMorse_phase_radius_of_phaseBand x ht hv k hBand'.le
  have hSmall : q < ‖H‖*(v/1600)^2/2 := by
    apply lt_of_le_of_lt hqP
    apply lt_of_lt_of_le _ hRadius
    rw [inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num : 0 < 10*(1600:ℝ)^2)
    nlinarith only [sq_nonneg (P-1000000),hP]
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hMem := dyson_band_small_phase_point_mem_morse_source x ht hv hMass k hBand' hσ
    hG hSrc hTarget hq hSmall hz hPhase
  have hBall : z ∈ Metric.ball s (v/400) := hSrc ▸ hMem
  have hLarge : z ∈ Metric.ball s (v/100) := Metric.mem_ball.mpr (by
    have h := Metric.mem_ball.mp hBall
    linarith only [h,hv])
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hLarge
  change finiteDysonPhase t (dysonGraphEdge t x u v) x z-
    finiteDysonPhase t (dysonGraphEdge t x u v) x s=H*(C z)^2/2 at hNF
  rw [hPhase,add_sub_cancel_left] at hNF
  have hAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hNorm : q=‖H‖*‖C z‖^2/2 := by
    have h := congrArg norm hNF
    simpa only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hq,hAbs,mul_one,Complex.norm_ofNat] using h
  have hMorse : 1 ≤ 5*v^2*‖H‖ :=
    one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le
  have hLower : (1/5:ℝ) ≤ ‖H‖*v^2 := by nlinarith only [hMorse]
  have hMul := mul_le_mul_of_nonneg_right hLower (sq_nonneg ‖C z‖)
  have hSq : ‖C z‖^2 ≤ 10*(P^2)⁻¹*v^2 := by
    have h := mul_le_mul_of_nonneg_right hqP (sq_nonneg v)
    nlinarith only [hNorm,hMul,h]
  have hBudget : 10*(25600:ℝ)^2*(P^2)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    apply (div_le_one (sq_pos_of_pos hP0)).mpr
    nlinarith only [sq_nonneg (P-1000000),hP]
  have hCSmall : ‖C z‖ ≤ v/25600 := by
    have hOne := mul_le_mul_of_nonneg_right hBudget (sq_nonneg v)
    have hTwo := mul_le_mul_of_nonneg_right hSq (sq_nonneg (25600:ℝ))
    nlinarith only [hOne,hTwo,hv,norm_nonneg (C z)]
  have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hBall).2
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  change ‖z-s‖ ≤ 2*‖C z-C s‖ at hInv
  rw [hZero,sub_zero] at hInv
  exact hInv.trans (by linarith only [hCSmall])

end
end AggarwalHuang
