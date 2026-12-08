import AggarwalHuang.MorseTubeConvexSignedBump
import AggarwalHuang.DysonMorseLeftTubeConnector

/-! # A genuine signed-bump connector avoiding its own real-phase contour -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem exists_dysonMorse_bumped_left_tube_connector {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hrSmall : 2*r ≤ v/1600)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hzRe : z.re ≤ -r/8) (hzNorm : ‖z‖ ≤ 2*r)
    (D : VerticalGraph)
    (hDPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (D.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (D.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (hStart : (G.symm ((-r:ℝ)*c)).re < (D.path (G.symm ((-r:ℝ)*c)).im).re) :
    ∃ U : DysonContourArc 0 1,
      U.path 0=G.symm ((-r:ℝ)*c) ∧ U.path 1=G.symm (z*c) ∧
      (∀ q ∈ Icc (0:ℝ) 1,U.path q=G.symm (morseTubeConvexSignedBump r z q*c)) ∧
      (∀ q ∈ Icc (0:ℝ) 1,
        U.path q ∈ ball (stieltjesSpectralPoint u v) (v/400) ∧
        0 < (U.path q).im ∧ (U.path q).re < (D.path (U.path q).im).re ∧
        (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
        ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r ∧
        ‖U.velocity q‖ ≤ 8*r ∧ ‖U.path q-stieltjesSpectralPoint u v‖ ≤ 4*r) ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r ∧
      (∀ q ∈ Ioo (0:ℝ) 1,
        (dysonSaddleMorseCoordinate x t u v (U.path q)/c).im ≠ 0 ∧
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).im ≠
          (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im) := by
  let C := dysonSaddleMorseCoordinate x t u v
  let κ := morseTubeConvexSignedBump r z
  let κ' := morseTubeConvexSignedBumpDeriv r z
  let W := fun q : ℝ => G.symm (κ q*c)
  let V := fun q : ℝ => (κ' q*c)*(deriv C (W q))⁻¹
  have hκ := morseTubeConvexSignedBump_tube_bounds hr hzRe hzNorm
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hκNorm (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖κ q*c‖ ≤ 2*r := by
    rw [norm_mul,hc,mul_one]
    exact (hκ.1 q hq).2.1
  have hArg (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : κ q*c ∈ G.target := hTarget (by
    rw [mem_closedBall,dist_zero_right]
    exact (hκNorm q hq).trans hrSmall)
  have hW (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : W q ∈ ball (stieltjesSpectralPoint u v) (v/400) := by
    rw [←hSrc]
    exact G.map_target (hArg q hq)
  have hCW (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : C (W q)=κ q*c := by
    rw [show C=(G:ℂ→ℂ) from hG.symm]
    exact G.right_inv (hArg q hq)
  have hCoord (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : C (W q)/c=κ q := by rw [hCW q hq,mul_div_cancel_right₀ _ hc0]
  have hUpper (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : 0 < (W q).im := by
    have h := (Complex.abs_im_le_norm (W q-stieltjesSpectralPoint u v)).trans_lt
      (by simpa only [dist_eq_norm] using mem_ball.mp (hW q hq))
    rw [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hPath : ContinuousOn W (Icc (0:ℝ) 1) := G.continuousOn_symm.comp
    ((continuous_morseTubeConvexSignedBump r z).mul continuous_const).continuousOn hArg
  have hVel (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt W (V q) q := by
    have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hArg q hq)).1
    simpa only [W,V,Function.comp_def,smul_eq_mul] using hInv.scomp q
      ((hasDerivAt_morseTubeConvexSignedBump r z q).mul_const c)
  have hCD : ContinuousOn (deriv C) (ball (stieltjesSpectralPoint u v) (v/100)) :=
    ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.deriv isOpen_ball).continuousOn
  have hComp : ContinuousOn (fun q => deriv C (W q)) (Icc (0:ℝ) 1) := hCD.comp hPath (by
    intro q hq
    have h := mem_ball.mp (hW q hq)
    apply mem_ball.mpr
    linarith only [h,hv])
  have hVCont : ContinuousOn V (Icc (0:ℝ) 1) :=
    (((continuous_morseTubeConvexSignedBumpDeriv r z).mul continuous_const).continuousOn).mul (hComp.inv₀ (by
      intro q hq
      have h := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass (hW q hq)
      intro he
      rw [he,zero_sub,norm_neg,norm_one] at h
      norm_num at h))
  have hVBound (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖V q‖ ≤ 8*r := by
    have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hArg q hq)).2
    change ‖(κ' q*c)*(deriv C (W q))⁻¹‖ ≤ _
    rw [norm_mul,norm_mul,hc,mul_one]
    exact (mul_le_mul (hκ.1 q hq).2.2 hInv (norm_nonneg _) (by positivity : 0 ≤ 4*r)).trans_eq (by ring)
  have hProjection (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (C (W q)/c).re ≤ -r/8 := by
    rw [hCoord q hq]
    exact (hκ.1 q hq).1
  have hNoD (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (W q).re ≠ (D.path (W q).im).re := by
    intro he
    have hPoint : W q=D.path (W q).im := Complex.ext he (D.im_path _).symm
    have hPhase := hDPhase (W q).im (hUpper q hq)
    rw [←hPoint] at hPhase
    have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection
      (hW q hq) hPhase.1 hPhase.2
    have h := hProjection q hq
    rw [hZero] at h
    linarith only [h,hr]
  let Δ := fun q : ℝ => (W q).re-(D.path (W q).im).re
  have hΔCont : ContinuousOn Δ (Icc (0:ℝ) 1) := (Complex.continuous_re.comp_continuousOn hPath).sub
    ((Complex.continuous_re.comp D.continuous_path).comp_continuousOn (Complex.continuous_im.comp_continuousOn hPath))
  have hΔ0 : Δ 0 < 0 := by simpa only [Δ,W,κ,morseTubeConvexSignedBump_zero,Complex.ofReal_neg] using sub_neg.mpr hStart
  have hLeft (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (W q).re < (D.path (W q).im).re := by
    by_contra hBad
    obtain ⟨q₀,hq₀,hZero⟩ := intermediate_value_Icc hq.1
      (hΔCont.mono (fun y hy => ⟨hy.1,hy.2.trans hq.2⟩))
      (show (0:ℝ) ∈ Icc (Δ 0) (Δ q) from ⟨hΔ0.le,sub_nonneg.mpr (le_of_not_gt hBad)⟩)
    exact hNoD q₀ ⟨hq₀.1,hq₀.2.trans hq.2⟩ (sub_eq_zero.mp hZero)
  have hDistance (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖W q-stieltjesSpectralPoint u v‖ ≤ 4*r := by
    have hs : stieltjesSpectralPoint u v ∈ ball (stieltjesSpectralPoint u v) (v/400) := mem_ball_self (by positivity)
    have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs (hW q hq)).2
    have hZero := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
    change ‖W q-stieltjesSpectralPoint u v‖ ≤ 2*‖C (W q)-C (stieltjesSpectralPoint u v)‖ at hInv
    change C (stieltjesSpectralPoint u v)=0 at hZero
    rw [hZero,sub_zero,hCW q hq] at hInv
    exact hInv.trans (by nlinarith only [hκNorm q hq])
  have hPhaseIm (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)).im ≠
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im := by
    have hqC : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
    have hLarge : W q ∈ ball (stieltjesSpectralPoint u v) (v/100) := mem_ball.mpr (by
      have h := mem_ball.mp (hW q hqC)
      linarith only [h,hv])
    have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 (W q) hLarge
    change finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=
      dysonSaddleHessian x u v*(C (W q))^2/2 at hNF
    rw [hCW q hqC] at hNF
    have hSquare : dysonSaddleHessian x u v*(κ q*c)^2/2=
        (‖dysonSaddleHessian x u v‖:ℂ)*(κ q)^2/2 := by
      calc
        _ = (dysonSaddleHessian x u v*c^2)*(κ q)^2/2 := by ring
        _ = _ := by rw [hDirection]
    rw [hSquare] at hNF
    have hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)).im-
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
          ‖dysonSaddleHessian x u v‖*(κ q).re*(κ q).im := by
      have h := congrArg Complex.im hNF
      rw [Complex.sub_im] at h
      rw [h]
      simp only [div_eq_mul_inv,pow_two,Complex.mul_im,Complex.mul_re,
        Complex.ofReal_im,Complex.ofReal_re,Complex.inv_re,Complex.inv_im,
        zero_mul,add_zero,sub_zero]
      norm_num
      ring
    have hκPos : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hκRe : (κ q).re ≠ 0 := by have h := (hκ.1 q hqC).1;linarith only [h,hr]
    have hκIm : (κ q).im ≠ 0 := morseTubeConvexSignedBump_im_ne_zero hr hzRe hzNorm hq
    intro he
    have hZero : ‖dysonSaddleHessian x u v‖*(κ q).re*(κ q).im=0 := by linarith only [hIm,he]
    exact mul_ne_zero (mul_ne_zero hκPos.ne' hκRe) hκIm hZero
  have hVI : IntervalIntegrable V volume 0 1 := hVCont.intervalIntegrable_of_Icc (by norm_num)
  let U : DysonContourArc 0 1 := {
    path := W
    velocity := V
    continuousOn_path := hPath
    hasDerivWithinAt_path := fun q hq => (hVel q ⟨hq.1.le,hq.2.le⟩).hasDerivWithinAt
    intervalIntegrable_velocity := hVI }
  refine ⟨U,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · simp only [U,W,κ,morseTubeConvexSignedBump_zero,Complex.ofReal_neg]
  · simp only [U,W,κ,morseTubeConvexSignedBump_one]
  · intro q hq
    exact ⟨hW q hq,hUpper q hq,hLeft q hq,hProjection q hq,by change ‖C (W q)‖ ≤ 2*r;rw [hCW q hq];exact hκNorm q hq,hVBound q hq,hDistance q hq⟩
  · calc
      ∫ q in (0:ℝ)..1,‖U.velocity q‖ ≤ ∫ q in (0:ℝ)..1,8*r :=
        intervalIntegral.integral_mono_on (by norm_num) hVI.norm intervalIntegrable_const (fun q hq => hVBound q hq)
      _ = 8*r := by simp
  · intro q hq
    exact ⟨by rw [hCoord q ⟨hq.1.le,hq.2.le⟩];exact morseTubeConvexSignedBump_im_ne_zero hr hzRe hzNorm hq,hPhaseIm q hq⟩

end
end AggarwalHuang
