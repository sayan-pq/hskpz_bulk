import AggarwalHuang.DysonMorseLeftTubeDoublePole
import AggarwalHuang.DysonDampedSignedKernel
import AggarwalHuang.DysonCountConjugation

/-! # Both reflected local descent pieces at an upper left-tube point -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def dysonMorseLeftTubeSignedDoublePoleKernel {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c z : ℂ) (e : Bool) (p : ℝ) : ℂ :=
  let W := dysonMorseRay G (I*c)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  dysonConjugateIf e (deriv W p)*(F (dysonConjugateIf e (W p))/F z)/(dysonConjugateIf e (W p)-z)^2

theorem dysonMorse_left_tube_signed_doublePole_integrable_integral_norm_le {m : ℕ}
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
    (hNorm : ‖G z‖ ≤ 2*dysonResidueRadialCutoff x u v P) (e : Bool) :
    let r := dysonResidueRadialCutoff x u v P
    let K := dysonMorseLeftTubeSignedDoublePoleKernel x t u v G c z e
    IntegrableOn K (Icc (-(10*r)) (10*r)) volume ∧
      (∫ p in Icc (-(10*r)) (10*r),‖K p‖) ≤ 10000/r := by
  intro r K
  let W := dysonMorseRay G (I*c)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let J := Icc (-(10*r)) (10*r)
  let U := dysonMorseLeftTubeDoublePoleKernel x t u v G c z
  obtain ⟨hUI,hUB⟩ := dysonMorse_left_tube_doublePole_integrable_integral_norm_le x ht hv hMass k hBand hP
    G hG hSrc hTarget hc hDirection hz hLeft hNorm
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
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
  have hOff (p : ℝ) (hp : p ∈ J) : W p ≠ z := by
    have hCoord := (dysonMorseRay_point_data x hv G hG hSrc hTarget hIc hSmall (abs_le.mpr hp)).2.2
    intro he
    change dysonSaddleMorseCoordinate x t u v (W p)=(p:ℂ)*(I*c) at hCoord
    rw [he] at hCoord
    have hAt : G z=dysonSaddleMorseCoordinate x t u v z := congrFun hG z
    have hEq : G z/c=(p:ℂ)*I := by rw [hAt,hCoord];field_simp [hc0]
    have hLeft' : (G z/c).re ≤ -r/8 := hLeft
    rw [hEq] at hLeft'
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero] at hLeft'
    linarith only [hLeft',hr]
  have hSignedOff (p : ℝ) (hp : p ∈ J) : dysonConjugateIf e (W p) ≠ z := by
    have hwUpper := im_dysonMorseRay_pos x hv G hG hSrc hTarget hIc hSmall (abs_le.mpr hp)
    cases e
    · exact hOff p hp
    · intro he
      have hIm := congrArg Complex.im he
      change (conj (W p)).im=z.im at hIm
      rw [Complex.conj_im] at hIm
      linarith only [hIm,hwUpper,hzUpper]
  have hDom (p : ℝ) (hp : p ∈ J) : ‖K p‖ ≤ ‖U p‖ := by
    have hwUpper := im_dysonMorseRay_pos x hv G hG hSrc hTarget hIc hSmall (abs_le.mpr hp)
    have hDist : ‖W p-z‖ ≤ ‖dysonConjugateIf e (W p)-z‖ := by
      simpa only [dysonConjugateIf,if_false] using norm_sub_le_signed_sub_of_upper hwUpper hzUpper e false
    have hD : 0 < ‖W p-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hOff p hp))
    have hFN : ‖F (dysonConjugateIf e (W p))‖=‖F (W p)‖ := by
      cases e
      · rfl
      · exact (congrArg norm (gaussianInverseHeatIntegrand_dyson_conj x t (dysonGraphEdge t x u v) (W p))).trans (Complex.norm_conj _)
    dsimp only [K,U,dysonMorseLeftTubeSignedDoublePoleKernel,dysonMorseLeftTubeDoublePoleKernel]
    simp only [norm_div,norm_pow,norm_mul,norm_dysonConjugateIf]
    change (‖deriv W p‖*(‖F (dysonConjugateIf e (W p))‖/‖F z‖))/‖dysonConjugateIf e (W p)-z‖^2 ≤
      (‖deriv W p‖*(‖F (W p)‖/‖F z‖))/‖W p-z‖^2
    rw [hFN]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD) (pow_le_pow_left₀ (norm_nonneg _) hDist 2)
  have hSignedPath : ContinuousOn (fun p => dysonConjugateIf e (W p)) J := (continuous_dysonConjugateIf e).comp_continuousOn hPath
  have hSignedVelocity : ContinuousOn (fun p => dysonConjugateIf e (deriv W p)) J := (continuous_dysonConjugateIf e).comp_continuousOn hVelocity
  have hFC : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hKC : ContinuousOn K J := (hSignedVelocity.mul ((hFC.comp_continuousOn hSignedPath).div_const (F z))).div
    ((hSignedPath.sub continuousOn_const).pow 2) (fun p hp => pow_ne_zero 2 (sub_ne_zero.mpr (hSignedOff p hp)))
  have hKI : IntegrableOn K J volume := hKC.integrableOn_compact isCompact_Icc
  have hBound := integral_mono_ae hKI.norm hUI.norm
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp => hDom p hp)
  exact ⟨hKI,hBound.trans hUB⟩

end
end AggarwalHuang
