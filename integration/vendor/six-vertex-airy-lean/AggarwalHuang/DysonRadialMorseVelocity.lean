import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonSmallPhasePointLocalization

/-! # Velocity control of the actual quadratic radial contour in the Morse chart -/

namespace AggarwalHuang
open Set Complex Filter
open scoped Topology
noncomputable section

theorem dyson_radial_morse_derivative_identity
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v r : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hS : DifferentiableAt ℝ S r)
    (hBall : S r ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (S q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*q^2/2:ℝ):ℂ)) :
    let C := dysonSaddleMorseCoordinate x t u v
    dysonSaddleHessian x u v*C (S r)*(deriv S r*deriv C (S r))=
      (‖dysonSaddleHessian x u v‖:ℂ)*(r:ℂ) := by
  intro C
  let H := dysonSaddleHessian x u v
  let s := stieltjesSpectralPoint u v
  have hLarge : S r ∈ Metric.ball s (v/100) := Metric.mem_ball.mpr (by
    have h := Metric.mem_ball.mp hBall
    linarith only [h,hv])
  have hC := ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hLarge)).hasDerivAt
  change HasDerivAt C (deriv C (S r)) (S r) at hC
  have hComp : HasDerivAt (fun q : ℝ => C (S q)) (deriv S r*deriv C (S r)) r := by
    simpa only [Function.comp_def,smul_eq_mul] using hC.scomp r hS.hasDerivAt
  have hLeft := (hComp.pow 2).const_mul (H/2)
  have hRight := ((((hasDerivAt_id r).ofReal_comp).pow 2).const_mul ((‖H‖:ℂ)/2))
  have hNear : ∀ᶠ q : ℝ in 𝓝 r, S q ∈ Metric.ball s (v/100) :=
    hS.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hLarge)
  have hEq : (fun q : ℝ => (H/2)*(C (S q))^2) =ᶠ[𝓝 r]
      (fun q : ℝ => ((‖H‖:ℂ)/2)*(q:ℂ)^2) := by
    filter_upwards [hNear] with q hq
    have h := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 (S q) hq
    change finiteDysonPhase t (dysonGraphEdge t x u v) x (S q)-
      finiteDysonPhase t (dysonGraphEdge t x u v) x s=H*(C (S q))^2/2 at h
    rw [hPhase q,add_sub_cancel_left] at h
    change ((‖H‖*q^2/2:ℝ):ℂ)=H*(C (S q))^2/2 at h
    push_cast at h
    linear_combination -h
  have hUnique := hLeft.unique (hRight.congr_of_eventuallyEq hEq)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,Complex.ofReal_one] at hUnique
  change H*C (S r)*(deriv S r*deriv C (S r))=(‖H‖:ℂ)*(r:ℂ)
  linear_combination hUnique

theorem norm_deriv_dyson_radial_curve_le_two_in_morse_chart
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v r : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hS : DifferentiableAt ℝ S r) (hr : r ≠ 0)
    (hBall : S r ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v (S r)‖=|r|)
    (hPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (S q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*q^2/2:ℝ):ℂ)) :
    ‖deriv S r‖ ≤ 2 := by
  let C := dysonSaddleMorseCoordinate x t u v
  have hId := congrArg norm (dyson_radial_morse_derivative_identity x ht hv hMass S hS hBall hPhase)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,hNorm] at hId
  have hPos : 0 < ‖dysonSaddleHessian x u v‖ * |r| :=
    mul_pos ((dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)) (abs_pos.mpr hr)
  have hUnit : ‖deriv S r‖*‖deriv C (S r)‖=1 := by
    apply mul_left_cancel₀ hPos.ne'
    change ‖dysonSaddleHessian x u v‖ * |r| *(‖deriv S r‖*‖deriv C (S r)‖)=
      ‖dysonSaddleHessian x u v‖ * |r| *1
    nlinarith only [hId]
  have hError := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hBall
  have hTri := norm_sub_norm_le (1:ℂ) (deriv C (S r))
  rw [norm_one,norm_sub_rev] at hTri
  have hLower : (7/8:ℝ) ≤ ‖deriv C (S r)‖ := by linarith only [hTri,hError]
  have hMul := mul_le_mul_of_nonneg_left hLower (norm_nonneg (deriv S r))
  nlinarith only [hMul,hUnit,norm_nonneg (deriv S r)]

end
end AggarwalHuang
