import AggarwalHuang.DysonSmallPhasePointLocalization

/-! # The actual radial ascent parameter equals the Morse-coordinate norm -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 500000

theorem norm_dysonMorseCoordinate_of_small_radial_ascent {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {r : ℝ} (hR : ‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹) :
    ‖dysonSaddleMorseCoordinate x t u v (S r)‖=|r| ∧
      ‖S r-stieltjesSpectralPoint u v‖ ≤ v/12800 := by
  have hQ : 0 ≤ ‖dysonSaddleHessian x u v‖*r^2/2 := by positivity
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ := 1) x ht hv hMass k hBand hP
    (Or.inl rfl) hQ hR (hUpper r) (by simpa only [Complex.ofReal_one,mul_one] using hPhase r)
  have hBall : S r ∈ Metric.ball (stieltjesSpectralPoint u v) (v/100) := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    linarith only [hSmall,hv]
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 (S r) hBall
  change finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=
      dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v (S r))^2/2 at hNF
  rw [hPhase,add_sub_cancel_left] at hNF
  have hNorm := congrArg norm hNF
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_mul,norm_pow,
    Complex.norm_ofNat] at hNorm
  norm_num only [abs_norm,sq_abs] at hNorm
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSq : ‖dysonSaddleMorseCoordinate x t u v (S r)‖^2=r^2 := by
    nlinarith only [hNorm,hH]
  refine ⟨?_,hSmall⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp (by simpa only [sq_abs] using hSq)

end
end AggarwalHuang
