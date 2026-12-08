import AggarwalHuang.DysonBandConnectorDefectIntegral
import AggarwalHuang.DysonMorseLeftTubeConnectorCountBound

/-! # Canonical descent sheets discharge the connector's actual graph-count bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dysonMorse_connector_graphCount_defect_integrable_bound {m : ℕ}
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
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hSaddle : G.path v=stieltjesSpectralPoint u v)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    {b : ℝ} (hb : 256*(P^2)⁻¹ ≤ b)
    (hLeft : ∀ q ∈ Icc (P^2)⁻¹ b,(positiveCurveExtension W (stieltjesSpectralPoint u v) q).re <
      (G.path (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im).re)
    (U : DysonContourArc 0 1)
    (hTube : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (G.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r)
    (hDistance : ∀ q ∈ Icc (0:ℝ) 1,‖U.path q-stieltjesSpectralPoint u v‖ ≤ 4*r)
    (hAvoidPhase : ∀ q ∈ Ioo (0:ℝ) 1,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).im ≠
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    let A := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ b from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hb)
    let K := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G z*
      nativeReflectedSimplePoleLogDefect A z
    IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86016 ∧
      ‖U.integral K‖ ≤ 86016 := by
  intro DH DL s hHighPath hLowPath
  have hP0 : 0 < P := by linarith only [hP]
  have hrCut := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hCutScale := (dysonResidueRadialCutoff_properties x u hv hP0).2
  have hrEq : r=dysonResidueRadialCutoff x u v P := by
    have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
      (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hSq : r^2=(dysonResidueRadialCutoff x u v P)^2 :=
      mul_left_cancel₀ hH.ne' (by linarith only [hScale,hCutScale])
    nlinarith only [hSq,hr,hrCut]
  have hPoint (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G (U.path q)‖ ≤ 192/r := by
    have hData := hTube q ⟨hq.1.le,hq.2.le⟩
    exact dysonMorse_left_tube_graphCount_norm_le x ht hv hMass WH WL hHU hHP hHE hHHeight
      hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect hGPhase hP hr hScale hSmall hc hDirection
      hData.1 hData.2.2.2.1 hData.2.2.2.2 hHighPath hLowPath
  exact dyson_band_connector_graphCount_defect_integrable_integral_norm_le x ht hv hMass k hBand hP
    W hUpper hPhase G hReflect hSaddle hb hLeft U (fun q hq => (hTube q hq).2.1)
    (by simpa only [hrEq] using hDistance) hAvoidPhase
    (by simpa only [hrEq] using hPoint) (by simpa only [hrEq] using hLength)

end
end AggarwalHuang
