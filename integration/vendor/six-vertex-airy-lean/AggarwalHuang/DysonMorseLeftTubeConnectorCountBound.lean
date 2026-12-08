import AggarwalHuang.DysonMorseLeftTubeGraphCountBound
import AggarwalHuang.DysonGraphCountIntegrandContinuity

/-! # The genuine derivative-count integral along a short left-tube connector -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_left_tube_connector_graphCount_integral_bound {m : ℕ}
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
    {c : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (U : DysonContourArc 0 1)
    (hTube : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (G.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    IntervalIntegrable (fun q => U.velocity q*dysonGraphCountIntegrand x t
      (dysonGraphEdge t x u v) G (U.path q)) volume 0 1 ∧
      ‖U.integral (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G)‖ ≤ 1536 := by
  intro DH DL s hHighPath hLowPath
  let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G
  have hCont : ContinuousOn (fun q => H (U.path q)) (Icc (0:ℝ) 1) := by
    intro q hq
    have hData := hTube q hq
    have hH := continuousAt_dysonGraphCountIntegrand_upper_of_separated x ht
      (dysonGraphEdge t x u v) G hBound hVel hM hData.2.1 (ne_of_gt hData.2.2.1)
    exact hH.comp_continuousWithinAt (U.continuousOn_path q hq)
  have hI : IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 :=
    U.intervalIntegrable_velocity.mul_continuousOn (by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hCont)
  have hPoint (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖H (U.path q)‖ ≤ 192/r := by
    have hData := hTube q hq
    exact dysonMorse_left_tube_graphCount_norm_le x ht hv hMass WH WL hHU hHP hHE hHHeight
      hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect hGPhase hP hr hScale hSmall hc hDirection
      hData.1 hData.2.2.2.1 hData.2.2.2.2 hHighPath hLowPath
  refine ⟨hI,?_⟩
  calc
    ‖U.integral H‖ ≤ ∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ q in (0:ℝ)..1,(192/r)*‖U.velocity q‖ :=
      intervalIntegral.integral_mono_on (by norm_num) hI.norm
        (U.intervalIntegrable_velocity.norm.const_mul _) (fun q hq => by
          rw [norm_mul,mul_comm (192/r)]
          exact mul_le_mul_of_nonneg_left (hPoint q hq) (norm_nonneg _))
    _ = (192/r)*(∫ q in (0:ℝ)..1,‖U.velocity q‖) := intervalIntegral.integral_const_mul _ _
    _ ≤ (192/r)*(8*r) := mul_le_mul_of_nonneg_left hLength (by positivity)
    _ = 1536 := by field_simp [hr.ne'];norm_num

end
end AggarwalHuang
