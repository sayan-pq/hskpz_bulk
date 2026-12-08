import AggarwalHuang.DysonMorseGraphCutOrientation
import AggarwalHuang.DysonTiltedEnclosingContour

/-! # A genuine native connector inside a left Morse-coordinate tube -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem exists_dysonMorse_left_tube_connector {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hrSmall : 2*r ≤ v/1600)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {c ζ₀ ζ₁ : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hζ₀ : ‖ζ₀‖ ≤ 2*r) (hζ₁ : ‖ζ₁‖ ≤ 2*r)
    (hLeft₀ : (ζ₀/c).re ≤ -r/8) (hLeft₁ : (ζ₁/c).re ≤ -r/8)
    (γ : VerticalGraph)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (hStart : (G.symm ζ₀).re < (γ.path (G.symm ζ₀).im).re) :
    ∃ U : DysonContourArc 0 1,
      U.path 0=G.symm ζ₀ ∧ U.path 1=G.symm ζ₁ ∧
      (∀ q ∈ Icc (0:ℝ) 1,U.path q=G.symm (((1-q:ℝ):ℂ)*ζ₀+(q:ℂ)*ζ₁)) ∧
      (∀ q ∈ Icc (0:ℝ) 1,0 < (U.path q).im ∧
        (U.path q).re < (γ.path (U.path q).im).re ∧
        (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
        ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r ∧
        ‖U.velocity q‖ ≤ 8*r) ∧
      ∫ q in (0:ℝ)..1,‖U.velocity q‖ ≤ 8*r := by
  let C := dysonSaddleMorseCoordinate x t u v
  let ζ : ℝ → ℂ := fun q => ((1-q:ℝ):ℂ)*ζ₀+(q:ℂ)*ζ₁
  let W : ℝ → ℂ := fun q => G.symm (ζ q)
  let V : ℝ → ℂ := fun q => (ζ₁-ζ₀)*(deriv C (W q))⁻¹
  have hζNorm (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖ζ q‖ ≤ 2*r := by
    have h0 : 0 ≤ 1-q := sub_nonneg.mpr hq.2
    calc
      ‖ζ q‖ ≤ ‖((1-q:ℝ):ℂ)*ζ₀‖+‖(q:ℂ)*ζ₁‖ := norm_add_le _ _
      _ = (1-q)*‖ζ₀‖+q*‖ζ₁‖ := by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg hq.1]
      _ ≤ (1-q)*(2*r)+q*(2*r) := add_le_add
        (mul_le_mul_of_nonneg_left hζ₀ h0) (mul_le_mul_of_nonneg_left hζ₁ hq.1)
      _ = 2*r := by ring
  have hArg (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ζ q ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right];exact (hζNorm q hq).trans hrSmall)
  have hW (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : W q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by
    rw [←hSrc];exact G.map_target (hArg q hq)
  have hCW (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : C (W q)=ζ q := by
    rw [show C=(G:ℂ→ℂ) from hG.symm];exact G.right_inv (hArg q hq)
  have hUpper (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : 0 < (W q).im := by
    have h := (Complex.abs_im_le_norm (W q-stieltjesSpectralPoint u v)).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp (hW q hq))
    rw [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hPath : ContinuousOn W (Icc (0:ℝ) 1) := G.continuousOn_symm.comp (by fun_prop) hArg
  have hVel (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt W (V q) q := by
    have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hArg q hq)).1
    have hAffine : HasDerivAt ζ (ζ₁-ζ₀) q := by
      convert (((hasDerivAt_const q (1:ℝ)).sub (hasDerivAt_id q)).ofReal_comp.mul_const ζ₀).add
        ((hasDerivAt_id q).ofReal_comp.mul_const ζ₁) using 1
      · funext q
        simp only [ζ, Pi.add_apply, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one, id_eq]
      · norm_num
        ring
    simpa only [W,V,Function.comp_def,smul_eq_mul] using hInv.scomp q hAffine
  have hCDeriv : ContinuousOn (deriv C) (Metric.ball (stieltjesSpectralPoint u v) (v/100)) :=
    ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.deriv Metric.isOpen_ball).continuousOn
  have hVL : ContinuousOn (fun q => deriv C (W q)) (Icc (0:ℝ) 1) := hCDeriv.comp hPath (by
    intro q hq
    have h := Metric.mem_ball.mp (hW q hq)
    apply Metric.mem_ball.mpr
    linarith only [h,hv])
  have hVCont : ContinuousOn V (Icc (0:ℝ) 1) := continuousOn_const.mul (hVL.inv₀ (by
    intro q hq
    have h := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass (hW q hq)
    intro h0
    rw [h0,zero_sub,norm_neg,norm_one] at h
    norm_num at h))
  have hVBound (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖V q‖ ≤ 8*r := by
    have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hArg q hq)).2
    have hDiff := norm_sub_le ζ₁ ζ₀
    change ‖(ζ₁-ζ₀)*(deriv C (W q))⁻¹‖ ≤ _
    rw [norm_mul]
    have h0 : ‖ζ₁-ζ₀‖ ≤ 4*r := by linarith only [hDiff,hζ₀,hζ₁]
    exact (mul_le_mul h0 hInv (norm_nonneg _) (by positivity : 0 ≤ 4*r)).trans_eq (by ring)
  have hProjection (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (C (W q)/c).re ≤ -r/8 := by
    rw [hCW q hq]
    have hEq : (ζ q/c).re=(1-q)*(ζ₀/c).re+q*(ζ₁/c).re := by
      simp only [ζ,add_div,mul_div_assoc,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
    rw [hEq]
    have h := add_le_add (mul_le_mul_of_nonneg_left hLeft₀ (sub_nonneg.mpr hq.2))
      (mul_le_mul_of_nonneg_left hLeft₁ hq.1)
    nlinarith only [h]
  have hNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (W q).re ≠ (γ.path (W q).im).re := by
    intro hEqual
    have hPoint : W q=γ.path (W q).im := Complex.ext hEqual (γ.im_path _).symm
    have hGraph := hγPhase (W q).im (hUpper q hq)
    rw [←hPoint] at hGraph
    have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection
      (hW q hq) hGraph.1 hGraph.2
    have h := hProjection q hq
    rw [hZero] at h
    linarith only [h,hr]
  let D : ℝ → ℝ := fun q => (W q).re-(γ.path (W q).im).re
  have hDCont : ContinuousOn D (Icc (0:ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn hPath).sub
      ((Complex.continuous_re.comp γ.continuous_path).comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hPath))
  have hD0 : D 0 < 0 := by simpa only [D,W,ζ,sub_zero,Complex.ofReal_one,one_mul,
    Complex.ofReal_zero,zero_mul,add_zero,sub_neg] using sub_neg.mpr hStart
  have hLeft (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (W q).re < (γ.path (W q).im).re := by
    by_contra hBad
    obtain ⟨q₀,hq₀,hZero⟩ := intermediate_value_Icc hq.1
      (hDCont.mono (by intro z hz;exact ⟨hz.1,hz.2.trans hq.2⟩))
      (show (0:ℝ) ∈ Icc (D 0) (D q) from ⟨hD0.le,sub_nonneg.mpr (le_of_not_gt hBad)⟩)
    exact hNo q₀ ⟨hq₀.1,hq₀.2.trans hq.2⟩ (sub_eq_zero.mp hZero)
  have hVI : IntervalIntegrable V volume 0 1 := ContinuousOn.intervalIntegrable (by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hVCont)
  let U : DysonContourArc 0 1 := {
    path := W
    velocity := V
    continuousOn_path := hPath
    hasDerivWithinAt_path := fun q hq => (hVel q ⟨hq.1.le,hq.2.le⟩).hasDerivWithinAt
    intervalIntegrable_velocity := hVI }
  refine ⟨U,?_,?_,fun _ _ => rfl,?_,?_⟩
  · simp only [U,W,ζ,sub_zero,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero]
  · simp only [U,W,ζ,sub_self,Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_one,one_mul]
  · intro q hq
    exact ⟨hUpper q hq,hLeft q hq,hProjection q hq,by change ‖C (W q)‖ ≤ 2*r;rw [hCW q hq];exact hζNorm q hq,hVBound q hq⟩
  · calc
      ∫ q in (0:ℝ)..1,‖U.velocity q‖ ≤ ∫ q in (0:ℝ)..1,8*r :=
        intervalIntegral.integral_mono_on (by norm_num)
          hVI.norm (intervalIntegrable_const)
          (fun q hq => hVBound q hq)
      _ = 8*r := by simp

end
end AggarwalHuang
