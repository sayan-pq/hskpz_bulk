import AggarwalHuang.DysonMorseOwnLeftEndpoint
import AggarwalHuang.DysonMorseCorePolynomialBudget
import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.DysonSeparatedKernelIntegrability
import AggarwalHuang.VerticalCauchyProductIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The actual local descent double-pole integral at a left-tube point -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonMorseLeftTubeDoublePoleKernel {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c z : ℂ) (p : ℝ) : ℂ :=
  let W := dysonMorseRay G (I*c)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  deriv W p*(F (W p)/F z)/(W p-z)^2

theorem dysonMorse_left_tube_doublePole_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {c z : ℂ}
    (hc : ‖c‖=1) (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ G.source)
    (hLeft : (G z/c).re ≤ -dysonResidueRadialCutoff x u v P/8)
    (hNorm : ‖G z‖ ≤ 2*dysonResidueRadialCutoff x u v P) :
    let r := dysonResidueRadialCutoff x u v P
    let K := dysonMorseLeftTubeDoublePoleKernel x t u v G c z
    IntegrableOn K (Icc (-(10*r)) (10*r)) volume ∧
      (∫ p in Icc (-(10*r)) (10*r),‖K p‖) ≤ 10000/r := by
  intro r K
  let W := dysonMorseRay G (I*c)
  let C := dysonSaddleMorseCoordinate x t u v
  let H := dysonSaddleHessian x u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let ζ := G z/c
  let J := Icc (-(10*r)) (10*r)
  let M := fun p : ℝ => 24*((r/8)^2+(p-ζ.im)^2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖H‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hCore := morse_core_phase_budget hP hCondition
  have hSmall : 10*r ≤ v/6400 := by
    have h10 : 10*r ≤ v/12800 := by
      apply (sq_le_sq₀ (by positivity : 0 ≤ 10*r) (by positivity : 0 ≤ v/12800)).mp
      nlinarith only [hCore,hScale,hH]
    linarith only [h10,hv]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hIc : ‖I*c‖ ≤ (8/7:ℝ) := by rw [norm_mul,norm_I,hc];norm_num
  have hzBall : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by rwa [hSrc] at hz
  have hzUpper : 0 < z.im := by
    have hDist := Metric.mem_ball.mp hzBall
    rw [dist_eq_norm] at hDist
    have hIm := Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
    linarith only [hDist,(abs_le.mp hIm).1,hv]
  have hPath : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv hMass G hG hSrc hTarget hIc hSmall
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hVelocity : ContinuousOn (deriv W) J := continuousOn_deriv_dysonMorseRay x ht hv hMass G hG hSrc hTarget hIc hSmall
  have hPoint (p : ℝ) (hp : p ∈ J) : W p ≠ z ∧ ‖K p‖ ≤ M p := by
    have hpAbs : |p| ≤ 10*r := abs_le.mpr hp
    obtain ⟨hArg,hw,hCoord⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hIc hSmall hpAbs
    have hCoord' : C (W p)=(p:ℂ)*(I*c) := hCoord
    have hcz : C z=G z := congrFun hG.symm z
    have hCW := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hzBall hw).1
    change ‖C (W p)-C z‖ ≤ (9/8:ℝ)*‖W p-z‖ at hCW
    have hCW2 : ‖C (W p)-C z‖ ≤ 2*‖W p-z‖ := by linarith only [hCW,norm_nonneg (W p-z)]
    have hNormCoord : ‖C (W p)-C z‖^2=ζ.re^2+(p-ζ.im)^2 := by
      rw [hCoord',hcz]
      have hEq : (p:ℂ)*(I*c)-G z=((p:ℂ)*I-ζ)*c := by dsimp only [ζ];field_simp [hc0]
      rw [hEq,norm_mul,hc,mul_one,Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero]
      ring
    have hLeft' : ζ.re ≤ -r/8 := hLeft
    have hRealSq : (r/8)^2 ≤ ζ.re^2 := by nlinarith only [hLeft',sq_nonneg (ζ.re+r/8),hr]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hCW2 2
    have hLower : (r/8)^2+(p-ζ.im)^2 ≤ 4*‖W p-z‖^2 := by rw [hNormCoord] at hSq;nlinarith only [hSq,hRealSq]
    have hDen : 0 < (r/8)^2+(p-ζ.im)^2 := by positivity
    have hD : 0 < ‖W p-z‖ := by
      by_contra h
      have hZero : ‖W p-z‖=0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
      rw [hZero] at hLower
      linarith only [hLower,hDen]
    have hOff : W p ≠ z := sub_ne_zero.mp (norm_ne_zero_iff.mp hD.ne')
    have hwUpper := im_dysonMorseRay_pos x hv G hG hSrc hTarget hIc hSmall hpAbs
    have hAvoid (w : ℂ) (hwu : 0 < w.im) (i : Fin (m+1)) : w ≠ (x i:ℂ) := by
      intro he
      have hi := congrArg Complex.im he
      simp only [Complex.ofReal_im] at hi
      linarith only [hi,hwu]
    have hNFw := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hArg
    change Φ (W p)-Φ (stieltjesSpectralPoint u v)=H*((p:ℂ)*(I*c))^2/2 at hNFw
    have hDescent : Φ (W p)-Φ (stieltjesSpectralPoint u v)= -((‖H‖*p^2/2:ℝ):ℂ) := by
      rw [hNFw]
      calc
        H*((p:ℂ)*(I*c))^2/2= -(H*c^2*(p:ℂ)^2/2) := by rw [mul_pow,mul_pow,I_sq];ring
        _ = _ := by rw [show H*c^2=(‖H‖:ℂ) from hDirection];push_cast;ring
    have hzLarge : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/100) := Metric.mem_ball.mpr (by
      have h := Metric.mem_ball.mp hzBall
      linarith only [h,hv])
    have hNFz := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hzLarge
    change Φ z-Φ (stieltjesSpectralPoint u v)=H*(C z)^2/2 at hNFz
    have hNBound : ‖H*(C z)^2/2‖ ≤ 4*(P^2)⁻¹ := by
      rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,hcz]
      have hSqNorm := pow_le_pow_left₀ (norm_nonneg (G z)) hNorm 2
      nlinarith only [hSqNorm,hScale,hH]
    have hQuarter : (P^2)⁻¹ ≤ 1/4 := by
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
      nlinarith only [hP,sq_nonneg (P-1000000)]
    have hRe : (Φ (W p)-Φ z).re ≤ 1 := by
      have hId : Φ (W p)-Φ z=(Φ (W p)-Φ (stieltjesSpectralPoint u v))-(Φ z-Φ (stieltjesSpectralPoint u v)) := by ring
      rw [hId,hDescent,hNFz,Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
      have hReal := (Complex.abs_re_le_norm (H*(C z)^2/2)).trans hNBound
      have hNonneg : 0 ≤ ‖H‖*p^2/2 := by positivity
      linarith only [(abs_le.mp hReal).1,hQuarter,hNonneg]
    have hGauge : ‖F (W p)/F z‖ ≤ 3 := by
      have hEq := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t
        (dysonGraphEdge t x u v) (dysonGraphEdge t x u v) (hAvoid _ hwUpper) (hAvoid _ hzUpper)
      change Complex.exp (Φ (W p)-Φ z)=F (W p)*(F z)⁻¹ at hEq
      rw [div_eq_mul_inv,←hEq,Complex.norm_exp]
      have hExp3 : Real.exp 1 ≤ 3 := by have h := Real.exp_one_lt_d9;linarith only [h]
      exact (Real.exp_le_exp.mpr hRe).trans hExp3
    have hV : ‖deriv W p‖ ≤ 2 := by
      rw [dysonMorseRay_deriv_eq x ht hv hMass G hG hSrc hTarget hIc hSmall hpAbs,norm_mul,norm_mul,norm_I,hc]
      simpa only [one_mul] using (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hArg).2
    have hInv : 1/‖W p-z‖^2 ≤ 4/((r/8)^2+(p-ζ.im)^2) :=
      (div_le_div_iff₀ (sq_pos_of_pos hD) hDen).mpr (by simpa only [one_mul] using hLower)
    refine ⟨hOff,?_⟩
    change ‖deriv W p*(F (W p)/F z)/(W p-z)^2‖ ≤ _
    rw [norm_div,norm_pow,norm_mul]
    calc
      _ ≤ 6/‖W p-z‖^2 := div_le_div_of_nonneg_right
        (by nlinarith only [mul_le_mul hV hGauge (norm_nonneg (F (W p)/F z)) (by norm_num : (0:ℝ) ≤ 2)]) (sq_nonneg _)
      _ = 6*(1/‖W p-z‖^2) := by ring
      _ ≤ 6*(4/((r/8)^2+(p-ζ.im)^2)) := mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ = M p := by dsimp only [M];ring
  have hFCont : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hKCont : ContinuousOn K J := by
    exact (hVelocity.mul ((hFCont.comp_continuousOn hPath).div_const (F z))).div
      ((hPath.sub continuousOn_const).pow 2) (fun p hp => pow_ne_zero 2 (sub_ne_zero.mpr (hPoint p hp).1))
  have hKI : IntegrableOn K J volume := hKCont.integrableOn_compact isCompact_Icc
  have hMC : Continuous M := by
    apply continuous_const.mul
    exact (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀ (fun p => by positivity)
  have hMI : IntegrableOn M J volume := hMC.continuousOn.integrableOn_compact isCompact_Icc
  have hInt := integral_mono_ae hKI.norm hMI
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp => (hPoint p hp).2)
  have hCauchy := integral_cauchy_shift_le (a:=-(10*r)) (b:=10*r) (c:=ζ.im) (by positivity : 0 < r/8)
  have hab : -(10*r) ≤ 10*r := by linarith only [hr]
  rw [intervalIntegral.integral_of_le hab,MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hCauchy
  have hBoundM : (∫ p in J,M p) ≤ 24*(Real.pi/(r/8)) := by
    dsimp only [M]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hCauchy (by norm_num)
  refine ⟨hKI,hInt.trans (hBoundM.trans ?_)⟩
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  apply (le_div_iff₀ hr).mpr
  field_simp [hr.ne']
  nlinarith only [hπ]

end
end AggarwalHuang
