import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonMorseRayPhaseJacobian

/-! # The actual inverse phase gradient has an integrable square-root singularity at the saddle -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 2600000

theorem sqrt_phase_mul_norm_inverse_gradient_le_four_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P σ q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hσ : σ=1 ∨ σ= -1) (hq : 0 < q) (hqCut : q ≤ (P^2)⁻¹)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q:ℝ):ℂ)) :
    Real.sqrt q*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖ ≤ 4*P := by
  let κ := ‖dysonSaddleHessian x u v‖
  let C := dysonSaddleMorseCoordinate x t u v
  let N := ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le x ht hv hMass k hBand hP hσ hq.le hqCut hw
    (by simpa only [Complex.ofReal_mul,mul_comm] using hPhase)
  have hBall : w ∈ ball (stieltjesSpectralPoint u v) (v/400) := mem_ball.mpr (by
    rw [dist_eq_norm]
    linarith only [hSmall,hv])
  obtain ⟨G,hG,hSrc,-,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hwG : w ∈ G.source := hSrc.symm ▸ hBall
  let d := C w
  have hArg : (1:ℂ)*d ∈ G.target := by
    rw [one_mul]
    change C w ∈ G.target
    rw [show C=(G:ℂ→ℂ) from hG.symm]
    exact G.map_source hwG
  have hGdw : G.symm d=w := by
    change G.symm (C w)=w
    rw [show C=(G:ℂ→ℂ) from hG.symm]
    exact G.left_inv hwG
  have hRay : dysonMorseRay G d 1=w := by
    simpa only [dysonMorseRay,Complex.ofReal_one,one_mul] using hGdw
  have hLarge : w ∈ ball (stieltjesSpectralPoint u v) (v/100) := mem_ball.mpr (by
    have h := mem_ball.mp hBall
    linarith only [h,hv])
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 w hLarge
  change finiteDysonPhase t (dysonGraphEdge t x u v) x w-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=
      dysonSaddleHessian x u v*d^2/2 at hNF
  rw [hPhase,add_sub_cancel_left] at hNF
  have hDirection : dysonSaddleHessian x u v*d^2=((σ*(2*q):ℝ):ℂ) := by
    push_cast at hNF ⊢
    linear_combination -2*hNF
  have hJac := norm_dysonMorseRay_deriv_eq_phaseInverseGradient_on_target x ht hv hMass hG hSrc d hArg
    (show 0 < 2*q from by positivity) hσ hDirection (show (1:ℝ) ≠ 0 by norm_num)
  rw [hRay] at hJac
  norm_num only [abs_one,mul_one] at hJac
  have hInv := dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hArg
  have hD := hInv.1.scomp (1:ℝ) (((hasDerivAt_id (1:ℝ)).ofReal_comp).mul_const d)
  have hDerv : deriv (dysonMorseRay G d) 1=d*(deriv C w)⁻¹ := by
    have h := hD.deriv
    change deriv (dysonMorseRay G d) 1=(1*d)*(deriv C (G.symm ((1:ℂ)*d)))⁻¹ at h
    simpa only [one_mul,hGdw] using h
  have hInvNorm : ‖(deriv C w)⁻¹‖ ≤ 2 := by
    have h := hInv.2
    change ‖(deriv C (G.symm ((1:ℂ)*d)))⁻¹‖ ≤ 2 at h
    simpa only [one_mul,hGdw] using h
  have hRayNorm : ‖deriv (dysonMorseRay G d) 1‖ ≤ 2*‖d‖ := by
    rw [hDerv,norm_mul]
    exact (mul_le_mul_of_nonneg_left hInvNorm (norm_nonneg d)).trans_eq (mul_comm _ _)
  have hMain : q*N ≤ ‖d‖ := by change _=2*q*N at hJac;linarith only [hJac,hRayNorm]
  have hσAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hScale : κ*‖d‖^2=2*q := by
    have h := congrArg norm hNF
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      hσAbs,one_mul,abs_of_pos hq] at h
    change q=κ*‖d‖^2/2 at h
    linarith only [h]
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ q*N) hMain 2
  have hScaled := mul_le_mul_of_nonneg_left hSq hκ.le
  have hKq : κ*q*N^2 ≤ 2 := by
    apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [hScaled,hScale]
  have hHeight := dysonSaddle_height_sq_le_count_mul_time x ht hv hMass
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hP0 : 0 < P := by linarith only [hP]
  have hNT := mul_le_mul hN' hT ht.le hP0.le
  have hV : v^2 ≤ P^2 := by nlinarith only [hHeight,hNT]
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hPV := mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ 5*κ)
  have hCondP : 1 ≤ 5*P^2*κ := by nlinarith only [hCond,hPV]
  have hA := mul_le_mul_of_nonneg_right hCondP (by positivity : 0 ≤ q*N^2)
  have hB := mul_le_mul_of_nonneg_left hKq (by positivity : 0 ≤ 5*P^2)
  have hMoment : q*N^2 ≤ 10*P^2 := by nlinarith only [hA,hB]
  apply (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt q*N) (by positivity : 0 ≤ 4*P)).mp
  rw [mul_pow,Real.sq_sqrt hq.le]
  nlinarith only [hMoment,sq_nonneg P]

end
end AggarwalHuang
