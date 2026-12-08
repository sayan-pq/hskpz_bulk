import AggarwalHuang.DysonCommonLeftConnectorObservationDifferenceBound
import AggarwalHuang.DysonBandConnectorDefectIntegral

/-! # The actual two-color difference times the genuine finite-arm branch defect -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_common_left_count_difference_defect_budget_le_one {P : ℝ} (hP : 1000000 ≤ P) :
    896000000*(P^6)⁻¹*Real.log P ≤ 1 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : (896000000:ℝ) ≤ P^2 := by nlinarith only [hP,sq_nonneg (P-1000000)]
  have hPow : P^2 ≤ P^5 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1 : (1:ℝ)≤P^3) (sq_nonneg P)
    convert h using 1 <;> ring
  have hP6 : 896000000*P ≤ P^6 := by
    exact mul_le_mul_of_nonneg_right (hP2.trans hPow) hP0.le
  have hLog : Real.log P ≤ P := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  rw [show 896000000*(P^6)⁻¹*Real.log P=(896000000*Real.log P)/P^6 by ring]
  apply (div_le_one (pow_pos hP0 6)).mpr
  exact (mul_le_mul_of_nonneg_left hLog (by norm_num)).trans hP6

theorem dyson_common_left_connector_count_difference_defect_bound {m : ℕ}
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
    let H := fun z => dysonGraphCountIntegrand x t a G₂ z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z
    let K := fun z => H z*nativeReflectedSimplePoleLogDefect C z
    IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 896000000*(P^6)⁻¹*Real.log P ∧
      ‖U.integral K‖ ≤ 896000000*(P^6)⁻¹*Real.log P := by
  intro C H K
  let ε := (P^2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hOrder : ε ≤ b := by linarith only [hε,hb]
  have hCutPos := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hCutScale := (dysonResidueRadialCutoff_properties x u hv hP0).2
  have hrEq : r=dysonResidueRadialCutoff x u v P := by
    have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hSq : r^2=(dysonResidueRadialCutoff x u v P)^2 := mul_left_cancel₀ hκ.ne' (by linarith only [hScale,hCutScale])
    nlinarith only [hSq,hr,hCutPos]
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  let B := (2000000*(P^6)⁻¹*Real.log P/r)*56
  have hBM : 0 ≤ 2000000*(P^6)⁻¹*Real.log P/r := by positivity
  have hKM : Measurable K := ((measurable_dysonGraphCountIntegrand x t a G₂).sub
    (measurable_dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph)).mul
      (measurable_nativeReflectedSimplePoleLogDefect hOrder C)
  have hBound (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : ‖K (U.path q)‖ ≤ B := by
    have hqC : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
    have hData := hTube q hqC
    have hNo : U.path q ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc ε b := by
      rintro ⟨p,hp,he⟩
      have hp0 : 0 < p := hε.trans_le hp.1
      have hSame := congrArg Complex.im (hPhase ⟨p,hp0⟩)
      simp only [Complex.add_im,Complex.ofReal_im,add_zero] at hSame
      exact hAvoidPhase q hq (by rw [←he,positiveCurveExtension_of_pos W _ hp0];exact hSame)
    have hD := dyson_band_fixed_phase_endpoint_defect_le_fiftySix x ht hv hMass k hBand hP W hUpper hPhase
      D.graph D.reflection D.at_saddle hb hLeftArm (U.path q) hData.2.1
      (by simpa only [hrEq] using hDistance q hqC) hNo
    have hH : ‖H (U.path q)‖ ≤ 2000000*(P^6)⁻¹*Real.log P/r := by
      dsimp only [H]
      rw [dysonGraphCountIntegrand_eq_on_common_left x ht a G₂ D.graph hB₂ hV₂ hM₂
        D.bounded_re D.velocity_measurable D.velocity_bound (hOtherLeft q hqC) hData.2.2.1]
      exact dysonMorse_left_tube_graphCount_observation_difference_tiny_bound x ht hv hMass k hBand
        hP hN hT hInv hA hAP hX hE hShift D hr hScale hSmall hc hDirection hData.1 hData.2.2.2.1 hData.2.2.2.2
    change ‖H (U.path q)*nativeReflectedSimplePoleLogDefect C (U.path q)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hH hD (norm_nonneg _) hBM
  obtain ⟨hI,hMassBound⟩ := U.measurable_kernel_interior_bound_integrable_norm_le (by norm_num) K hKM hBound
  have hFinal : (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 896000000*(P^6)⁻¹*Real.log P := by
    calc
      _ ≤ B*(∫ q in (0:ℝ)..1,‖U.velocity q‖) := hMassBound
      _ ≤ B*(8*r) := mul_le_mul_of_nonneg_left hLength (by dsimp only [B];positivity)
      _ = _ := by dsimp only [B];field_simp;ring
  exact ⟨hI,hFinal,(intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans hFinal⟩

end
end AggarwalHuang
