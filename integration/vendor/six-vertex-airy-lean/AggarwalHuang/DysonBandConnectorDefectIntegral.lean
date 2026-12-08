import AggarwalHuang.DysonBandFixedPhaseEndpointDefectBound
import AggarwalHuang.DysonArcPoleDefectMeasurable
import AggarwalHuang.DysonGraphCountCauchyReciprocity
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Genuine finite-arm defect integrals along an interior phase-avoiding connector -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_band_connector_graphCount_defect_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (D : VerticalGraph) (hReflection : ∀ y,D.path (-y)=conj (D.path y))
    (hSaddle : D.path v=stieltjesSpectralPoint u v)
    (hb : 256*(P^2)⁻¹ ≤ b)
    (hLeft : ∀ q ∈ Icc (P^2)⁻¹ b,(positiveCurveExtension W (stieltjesSpectralPoint u v) q).re <
      (D.path (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im).re)
    (U : DysonContourArc 0 1)
    (hUUpper : ∀ q ∈ Icc (0:ℝ) 1,0 < (U.path q).im)
    (hDistance : ∀ q ∈ Icc (0:ℝ) 1,
      ‖U.path q-stieltjesSpectralPoint u v‖ ≤ 4*dysonResidueRadialCutoff x u v P)
    (hAvoidPhase : ∀ q ∈ Ioo (0:ℝ) 1,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).im ≠
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hCount : ∀ q ∈ Ioo (0:ℝ) 1,
      ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D (U.path q)‖ ≤
        192/dysonResidueRadialCutoff x u v P)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*dysonResidueRadialCutoff x u v P) :
    let A := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ b from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hb)
    let K := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D z*
      nativeReflectedSimplePoleLogDefect A z
    IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86016 ∧
      ‖U.integral K‖ ≤ 86016 := by
  intro A K
  let ε := (P^2)⁻¹
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hε : 0 < ε := inv_pos.mpr (sq_pos_of_pos hP0)
  have hεb : ε ≤ b := by linarith only [hb,hε]
  have hKM : Measurable K := (measurable_dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D).mul
    (measurable_nativeReflectedSimplePoleLogDefect hεb A)
  have hBound (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : ‖K (U.path q)‖ ≤ (192/r)*56 := by
    have hqC : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
    have hNo : U.path q ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc ε b := by
      rintro ⟨p,hp,he⟩
      have hp0 : 0 < p := hε.trans_le hp.1
      have hP := hPhase ⟨p,hp0⟩
      have hAt : positiveCurveExtension W (stieltjesSpectralPoint u v) p=W ⟨p,hp0⟩ := by
        simp only [positiveCurveExtension,dif_pos hp0]
      have hSame := congrArg Complex.im hP
      simp only [Complex.add_im,Complex.ofReal_im,add_zero] at hSame
      exact hAvoidPhase q hq (by rw [←he,hAt];exact hSame)
    have hD := dyson_band_fixed_phase_endpoint_defect_le_fiftySix x ht hv hMass k hBand hP
      W hUpper hPhase D hReflection hSaddle hb hLeft (U.path q) (hUUpper q hqC)
      (hDistance q hqC) hNo
    change ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D (U.path q)*
      nativeReflectedSimplePoleLogDefect A (U.path q)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hCount q hq) hD (norm_nonneg _) (by positivity)
  obtain ⟨hI,hMassBound⟩ := U.measurable_kernel_interior_bound_integrable_norm_le
    (by norm_num) K hKM hBound
  have hFinal : (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86016 := by
    calc
      _ ≤ ((192/r)*56)*(∫ q in (0:ℝ)..1,‖U.velocity q‖) := hMassBound
      _ ≤ ((192/r)*56)*(8*r) := mul_le_mul_of_nonneg_left hLength (by positivity)
      _ = 86016 := by field_simp [hr.ne'];norm_num
  exact ⟨hI,hFinal,(intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans hFinal⟩

end
end AggarwalHuang
