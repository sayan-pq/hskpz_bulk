import AggarwalHuang.DysonMorseInversePhasePair
import AggarwalHuang.DysonMorseLocalRegularity

/-! # A complex local Morse point paired with a far point on its true descent -/
namespace AggarwalHuang
open Complex Set Metric
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dysonMorse_tube_far_descent_phase_gap {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r ε q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (_hr : 0 < r) (hε : 0 < ε)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=ε)
    {z w : ℂ} (hz : z ∈ ball (stieltjesSpectralPoint u v) (v/400))
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hq : 100*ε ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    q/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x z‖ := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hLarge : z ∈ ball s (v/100) := by
    have h := mem_ball.mp hz
    apply mem_ball.mpr
    linarith only [h,hv]
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hLarge
  change Φ z-Φ s=dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v z)^2/2 at hNF
  have hLocal : ‖Φ z-Φ s‖ ≤ 4*ε := by
    rw [hNF,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    have hSq : ‖dysonSaddleMorseCoordinate x t u v z‖^2 ≤ 4*r^2 := by
      nlinarith only [hCoord,norm_nonneg (dysonSaddleMorseCoordinate x t u v z),_hr]
    have hMul := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u v))
    nlinarith only [hMul,hScale]
  have hFar : ‖Φ w-Φ s‖=q := by
    dsimp only [Φ,s]
    rw [hPhase,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    linarith only [hq,hε]
  have hTri := norm_sub_le_norm_sub_add_norm_sub (Φ w) (Φ z) (Φ s)
  rw [hFar] at hTri
  nlinarith only [hTri,hLocal,hq,hε]

theorem dysonMorse_tube_far_descent_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r ε q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hε : 0 < ε)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=ε)
    (hSmall : 9*r/4 ≤ v/1600)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {c z w : ℂ} (hc : ‖c‖=1)
    (hz : z ∈ G.source) (hCoord : ‖G z‖ ≤ 2*r)
    (hw : 0 < w.im) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hq : 100*ε ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    let p := G z/c
    (r/4)*‖deriv (fun ζ : ℂ => G.symm (ζ*c)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖/‖z-w‖^2 ≤
      16*(1+q⁻¹)*(1+(Real.log (‖z-star w‖/‖z-w‖))^2) := by
  intro p
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hP : ‖p‖ ≤ 2*r := by simpa only [p,norm_div,hc,div_one] using hCoord
  have hRecover : G.symm (p*c)=z := by rw [show p*c=G z from div_mul_cancel₀ _ hc0];exact G.left_inv hz
  have hScaleDisk : ‖dysonSaddleHessian x u v*c^2/2‖*(r/4)^2=ε/16 := by
    rw [norm_div,norm_mul,norm_pow,hc,one_pow,mul_one,Complex.norm_ofNat]
    nlinarith only [hScale]
  have hSmallDisk : (‖p‖+r/4)*‖c‖ ≤ v/1600 := by rw [hc,mul_one];linarith only [hP,hSmall]
  have hGap := dysonMorse_tube_far_descent_phase_gap x ht hv hMass hr hε hScale
    (hSrc ▸ hz) (by simpa only [←hG] using hCoord) hq hPhase
  have hBandW : |(finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
    rw [hPhase]
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hBand
  have hCritical : ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖=q := by
    rw [hPhase,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    linarith only [hq,hε]
  have hBound := dysonMorse_far_phase_pair_bound x ht hv hv hMass hMass hG hSrc hTarget
    (by positivity : 0 < r/4) hc0 hw hSmallDisk (by linarith only [hP,hr] : ‖p‖ ≤ 10*(r/4)) hScaleDisk
    (by rw [hRecover];linarith only [hGap,hq,hε] : 50*(ε/16) ≤ _)
    k (by linarith only [hq,hε] : 0 < q) hBandW hCritical
    (by rw [hRecover];exact hGap)
  change _ ≤ 16*(1+q⁻¹)*(1+(Real.log (‖z-conj w‖/‖z-w‖))^2)
  simpa only [hRecover] using hBound

theorem dysonMorse_inverse_complex_ray_derivative_norm_lower {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    {c z : ℂ} (hc : ‖c‖=1) (hz : z ∈ G.source) :
    (1/2:ℝ) ≤ ‖deriv (fun ζ : ℂ => G.symm (ζ*c)) (G z/c)‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hArg : G z/c*c ∈ G.target := by rw [div_mul_cancel₀ _ hc0];exact G.map_source hz
  have hRecover : G.symm (G z/c*c)=z := by rw [div_mul_cancel₀ _ hc0];exact G.left_inv hz
  have hInverse := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hArg).1
  rw [hRecover] at hInverse
  have hD := hInverse.comp (G z/c) ((hasDerivAt_id (G z/c)).mul_const c)
  have hDeriv : deriv (fun ζ : ℂ => G.symm (ζ*c)) (G z/c)=c*(deriv C z)⁻¹ := by
    simpa only [Function.comp_def,id_eq,one_mul,mul_one,smul_eq_mul,C,mul_comm] using hD.deriv
  rw [hDeriv,norm_mul,hc,one_mul]
  have hNear := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass (hSrc ▸ hz)
  change ‖deriv C z-1‖ ≤ (1/8:ℝ) at hNear
  have hNorm : ‖deriv C z‖ ≤ 9/8 := by
    have h := norm_add_le (deriv C z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,hNear]
  have hNe : deriv C z ≠ 0 := by intro h;rw [h,zero_sub,norm_neg,norm_one] at hNear;norm_num at hNear
  have hProduct : ‖(deriv C z)⁻¹‖*‖deriv C z‖=1 := by
    rw [←norm_mul,inv_mul_cancel₀ hNe,norm_one]
  nlinarith only [hProduct,hNorm,norm_nonneg ((deriv C z)⁻¹)]

theorem dysonMorse_tube_far_descent_inverse_gradient_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r ε q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hε : 0 < ε)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=ε)
    (hSmall : 9*r/4 ≤ v/1600)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {c z w : ℂ} (hc : ‖c‖=1)
    (hz : z ∈ G.source) (hCoord : ‖G z‖ ≤ 2*r)
    (hw : 0 < w.im) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hq : 100*ε ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    r*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖/‖z-w‖^2 ≤
      128*(1+q⁻¹)*(1+(Real.log (‖z-star w‖/‖z-w‖))^2) := by
  have hPair := dysonMorse_tube_far_descent_pair_bound x ht hv hMass hr hε hScale hSmall
    G hG hSrc hTarget hc hz hCoord hw k hBand hq hPhase
  have hLower := dysonMorse_inverse_complex_ray_derivative_norm_lower x ht hv hMass G hG hSrc hc hz
  let V := ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖/‖z-w‖^2
  let D := ‖deriv (fun ζ : ℂ => G.symm (ζ*c)) (G z/c)‖
  let B := (1+q⁻¹)*(1+(Real.log (‖z-star w‖/‖z-w‖))^2)
  have hPair' : (r/4)*D*V ≤ 16*B := by
    dsimp only [D,V,B]
    convert hPair using 1 <;> ring
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hMultiply := mul_le_mul_of_nonneg_right hLower (mul_nonneg hr.le hV)
  have hFinal : r*V ≤ 128*B := by nlinarith only [hPair',hMultiply]
  convert hFinal using 1 <;> dsimp only [V,B] <;> ring

end
end AggarwalHuang
