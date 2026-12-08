import AggarwalHuang.DysonTinyMorseFarPhasePair

/-! # The actual phase and height of every point in the tiny Morse interval -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_tiny_morse_descent_point_data {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P r p : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) {d : ℂ} (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ))
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹) (hp : |p| ≤ r) :
    let β := ‖dysonSaddleHessian x u v‖*p^2/2
    0 ≤ β ∧ β ≤ (P^2)⁻¹ ∧ r ≤ v/6400 ∧ 0 < (dysonMorseRay G d p).im ∧
      finiteDysonPhase t (dysonGraphEdge t x u v) x (dysonMorseRay G d p)=
        dysonCriticalPhase x ht (dysonGraphEdge t x u v)-(β:ℂ) := by
  intro β
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall := (phase_radius_budget_of_conditioning hP hκ hv hr.le hScale hCond).1
  have hρ : r ≤ v/6400 := by linarith only [hSmall,hv]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hPhaseRay := dysonMorseRay_phase_eq x ht hv hMass G hG hSrc hTarget hdU hρ hp
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ (P^2)⁻¹ := by
    have hSq := (sq_le_sq₀ (abs_nonneg p) hr.le).mpr hp
    rw [sq_abs] at hSq
    have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
    dsimp only [β]
    nlinarith only [hMul,hScale]
  refine ⟨hβ,hβUpper,hρ,im_dysonMorseRay_pos x hv G hG hSrc hTarget hdU hρ hp,?_⟩
  rw [dysonCriticalPhase_eq_mass_saddle x ht hv hMass rfl]
  change finiteDysonPhase t (dysonGraphEdge t x u v) x (dysonMorseRay G d p)-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=
      (dysonSaddleHessian x u v*d^2)*(p:ℂ)^2/2 at hPhaseRay
  rw [hDirection] at hPhaseRay
  dsimp only [β]
  push_cast at hPhaseRay ⊢
  linear_combination hPhaseRay

end
end AggarwalHuang
