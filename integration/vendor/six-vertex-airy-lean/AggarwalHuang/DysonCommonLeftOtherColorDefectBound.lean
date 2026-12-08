import AggarwalHuang.DysonCommonLeftCountDifferenceDefectBound
import AggarwalHuang.DysonMorseLeftTubeGraphCountBound

/-! # The second actual count color has a uniform genuine connector-defect bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_common_left_connector_other_color_defect_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P r a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (G₂ : VerticalGraph) {B₂ M₂ : ℝ}
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hV₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hSmall : 8*r ≤ v/400) {c : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (U : DysonContourArc 0 1)
    (hTube : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (D.graph.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r)
    (hOtherLeft : ∀ q ∈ Icc (0:ℝ) 1,(U.path q).re < (G₂.path (U.path q).im).re)
    (hDistance : ∀ q ∈ Icc (0:ℝ) 1,‖U.path q-stieltjesSpectralPoint u v‖ ≤ 4*r)
    (hAvoidPhase : ∀ q ∈ Ioo (0:ℝ) 1,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).im ≠
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    {b : ℝ} (hb : 256*(P^2)⁻¹ ≤ b)
    (hLeftArm : ∀ q ∈ Icc (P^2)⁻¹ b,(positiveCurveExtension W (stieltjesSpectralPoint u v) q).re <
      (D.graph.path (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im).re) :
    let C := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ b from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hb)
    let K := fun z => dysonGraphCountIntegrand x t a G₂ z*nativeReflectedSimplePoleLogDefect C z
    IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86017 ∧
      ‖U.integral K‖ ≤ 86017 := by
  intro C K
  let K0 := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z*
    nativeReflectedSimplePoleLogDefect C z
  let J := fun z => (dysonGraphCountIntegrand x t a G₂ z-
    dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z)*nativeReflectedSimplePoleLogDefect C z
  have hDiff := dyson_common_left_connector_count_difference_defect_bound (a:=a) x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE hShift D G₂ hB₂ hV₂ hM₂ hr hScale hSmall hc hDirection
    U hTube hLength hOtherLeft hDistance hAvoidPhase W hUpper hPhase hb hLeftArm
  have hP0 : 0 < P := by linarith only [hP]
  have hCutPos := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hCutScale := (dysonResidueRadialCutoff_properties x u hv hP0).2
  have hrEq : r=dysonResidueRadialCutoff x u v P := by
    have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hSq : r^2=(dysonResidueRadialCutoff x u v P)^2 := mul_left_cancel₀ hκ.ne' (by linarith only [hScale,hCutScale])
    nlinarith only [hSq,hr,hCutPos]
  have hCount (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph (U.path q)‖ ≤
        192/dysonResidueRadialCutoff x u v P := by
    have hData := hTube q ⟨hq.1.le,hq.2.le⟩
    rw [←hrEq]
    exact dysonMorse_left_tube_graphCount_norm_le x ht hv hMass D.high D.low D.high_upper D.high_phase
      D.high_endpoint D.high_height D.low_upper D.low_phase D.low_endpoint D.low_mass D.low_height
      D.graph D.bounded_re D.velocity_measurable D.velocity_bound D.reflection D.velocity_reflection D.phase
      hP hr hScale hSmall hc hDirection hData.1 hData.2.2.2.1 hData.2.2.2.2 D.high_path D.low_path
  have hOwn := dyson_band_connector_graphCount_defect_integrable_integral_norm_le x ht hv hMass k hBand hP
    W hUpper hPhase D.graph D.reflection D.at_saddle hb hLeftArm U (fun q hq => (hTube q hq).2.1)
    (by simpa only [hrEq] using hDistance) hAvoidPhase hCount (by simpa only [hrEq] using hLength)
  have hDI : IntervalIntegrable (fun q => U.velocity q*J (U.path q)) volume 0 1 := hDiff.1
  have hOI : IntervalIntegrable (fun q => U.velocity q*K0 (U.path q)) volume 0 1 := hOwn.1
  have hAlgebra (z : ℂ) : K z=J z+K0 z := by dsimp only [K,J,K0];ring
  have hI : IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 := (hDI.add hOI).congr (by
    intro q _
    change U.velocity q*J (U.path q)+U.velocity q*K0 (U.path q)=U.velocity q*K (U.path q)
    rw [hAlgebra]
    ring)
  have hBound : (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86017 := by
    calc
      _ ≤ ∫ q in (0:ℝ)..1,‖U.velocity q*J (U.path q)‖+‖U.velocity q*K0 (U.path q)‖ :=
        intervalIntegral.integral_mono_on (by norm_num) hI.norm (hDI.norm.add hOI.norm) (fun q _ => by
          rw [hAlgebra,mul_add]
          exact norm_add_le _ _)
      _ = (∫ q in (0:ℝ)..1,‖U.velocity q*J (U.path q)‖)+(∫ q in (0:ℝ)..1,‖U.velocity q*K0 (U.path q)‖) :=
        intervalIntegral.integral_add hDI.norm hOI.norm
      _ ≤ 86017 := by
        have hSmallDiff := hDiff.2.1.trans (dyson_common_left_count_difference_defect_budget_le_one hP)
        linarith only [hSmallDiff,hOwn.2.1]
  exact ⟨hI,hBound,(intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans hBound⟩

end
end AggarwalHuang
