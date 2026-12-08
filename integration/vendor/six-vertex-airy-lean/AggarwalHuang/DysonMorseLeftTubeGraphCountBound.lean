import AggarwalHuang.DysonMorseLeftTubePhaseBound
import AggarwalHuang.DysonGraphCountExtension

/-! # The genuine whole-graph derivative-count kernel is uniformly bounded in the left tube -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_left_tube_graphCount_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q, 0 < (WH q).im)
    (hHP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q, 0 < (WL q).im)
    (hLP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q, t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y, |(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (hVelReflect : ∀ y, 0 < y → G.velocity (-y) = -conj (G.velocity y))
    (hGPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    {P r : ℝ} (hP : 1000000 ≤ P) (hr : 0 < r)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹) (hSmall : 8*r ≤ v/400)
    {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G z‖ ≤ 192/r := by
  intro DH DL s hHighPath hLowPath
  have hzUpper : 0 < z.im := by
    have h := (Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hAvoid : (G.path z.im).re ≠ z.re := by
    intro hEqual
    have hPoint : G.path z.im=z := Complex.ext hEqual (G.im_path _)
    have hPhase := hGPhase z.im hzUpper
    rw [hPoint] at hPhase
    have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection hz hPhase.1 hPhase.2
    rw [hZero] at hLeft
    linarith only [hLeft,hr]
  obtain ⟨_,_,_,_,_,hEq⟩ := dyson_descent_derivative_singlePole_phase_transfer x ht hv hMass
    WH WL hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect z hAvoid
    hHighPath hLowPath
  have hH := dysonMorse_left_tube_derivative_phase_integrable_norm_bound x ht hv hMass hP hr hScale hSmall
    hc hDirection hz hLeft hNorm WH hHU hHP
  have hL := dysonMorse_left_tube_derivative_phase_integrable_norm_bound x ht hv hMass hP hr hScale hSmall
    hc hDirection hz hLeft hNorm WL hLU hLP
  dsimp only [dysonGraphCountIntegrand]
  rw [hEq]
  have hFirst := norm_sub_le
    (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH z q)
    (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL z q)
  have hSecond := norm_sub_le
    (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH (star z) q)
    (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL (star z) q)
  have hTotal := norm_sub_le
    ((∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH z q)-
      (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL z q))
    (star ((∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH (star z) q)-
      (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL (star z) q)))
  rw [norm_star] at hTotal
  have hH0 : ‖∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH z q‖ ≤ 48/r := (hH false).2.2
  have hH1 : ‖∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH (star z) q‖ ≤ 48/r := (hH true).2.2
  have hL0 : ‖∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL z q‖ ≤ 48/r := (hL false).2.2
  have hL1 : ‖∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL (star z) q‖ ≤ 48/r := (hL true).2.2
  have hConst : 192/r=48/r+48/r+48/r+48/r := by ring
  exact hTotal.trans (by linarith only [hFirst,hSecond,hH0,hH1,hL0,hL1,hConst])

end
end AggarwalHuang
