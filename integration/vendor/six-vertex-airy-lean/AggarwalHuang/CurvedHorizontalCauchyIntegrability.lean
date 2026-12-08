import AggarwalHuang.VerticalPoleLogSlice
import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite Cauchy integrability from a genuine logarithmic height moment -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem integral_horizontal_cauchy_slice_le_log_height {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) {z : ℂ} (hz : ‖z‖ ≤ B) (hIm : z.im ≠ 0) :
    IntegrableOn (fun q : ℝ => ‖(q:ℂ)-z‖⁻¹) (Icc (-R) R) ∧
      (∫ q in Icc (-R) R,‖(q:ℂ)-z‖⁻¹) ≤
        2+2*|Real.log (R+B+1)|+2*|Real.log (|z.im|)| := by
  let T := R+B+1
  let h := |z.im|
  have hT : 0 < T := by dsimp only [T];linarith only [hR,hB]
  have hh : 0 < h := abs_pos.mpr hIm
  have hReal : |z.re| ≤ B := (Complex.abs_re_le_norm z).trans hz
  have hHeight : h ≤ T := by
    have hImBound := (Complex.abs_im_le_norm z).trans hz
    dsimp only [h,T]
    linarith only [hImBound,hR]
  have hPoint (q : ℝ) : ‖(q:ℂ)-z‖⁻¹=verticalPoleSlice h (q-z.re) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,
      verticalPoleSlice,h,sq_abs]
    rw [add_comm]
    simp only [pow_two,neg_mul_neg]
  have hC : Continuous (fun q : ℝ => ‖(q:ℂ)-z‖⁻¹) := by
    simp_rw [hPoint]
    exact (continuous_verticalPoleSlice hh.ne').comp (continuous_id.sub continuous_const)
  have hInt : IntegrableOn (fun q : ℝ => ‖(q:ℂ)-z‖⁻¹) (Icc (-R) R) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hR] : -R ≤ R) enorm_ne_top).mp
    (hC.intervalIntegrable (-R) R)
  refine ⟨hInt,?_⟩
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith only [hR] : -R ≤ R)]
  have hShift : (∫ q in (-R)..R,‖(q:ℂ)-z‖⁻¹)=
      ∫ q in (-R-z.re)..(R-z.re),verticalPoleSlice h q := by
    simp_rw [hPoint]
    exact intervalIntegral.integral_comp_sub_right _ z.re
  rw [hShift]
  have hMono : (∫ q in (-R-z.re)..(R-z.re),verticalPoleSlice h q) ≤
      ∫ q in (-T)..T,verticalPoleSlice h q := by
    apply intervalIntegral.integral_mono_interval
      (by dsimp only [T];linarith only [(abs_le.mp hReal).2])
      (by linarith only [hR])
      (by dsimp only [T];linarith only [(abs_le.mp hReal).1])
      (ae_of_all _ fun _ => by unfold verticalPoleSlice;positivity)
      ((continuous_verticalPoleSlice hh.ne').intervalIntegrable _ _)
  apply (hMono.trans (integral_verticalPoleSlice_le hh hHeight)).trans
  rw [Real.log_div hT.ne' hh.ne']
  dsimp only [T,h]
  linarith only [le_abs_self (Real.log (R+B+1)),neg_abs_le (Real.log |z.im|)]

theorem integrable_curved_horizontal_cauchy_of_log_height
    {R c d : ℝ} (hR : 0 ≤ R) (hcd : c ≤ d) (ψ : ℝ → ℂ)
    (hψ : Measurable ψ) (hCont : ContinuousOn ψ (Icc c d))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(ψ r).im ≠ 0)
    (hLog : IntervalIntegrable (fun r => |Real.log (|(ψ r).im|)|) volume c d) :
    Integrable (fun p : ℝ × ℝ => ‖(p.1:ℂ)-ψ p.2‖⁻¹)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc c d))) := by
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let ν := (volume : Measure ℝ).restrict (Icc c d)
  let F := fun p : ℝ × ℝ => ‖(p.1:ℂ)-ψ p.2‖⁻¹
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBound (r : ℝ) (hr : r ∈ Icc c d) : ‖ψ r‖ ≤ B := (hB₀ r hr).trans (le_max_left _ _)
  have hFM : Measurable F := (((Complex.continuous_ofReal.measurable.comp measurable_fst).sub
    (hψ.comp measurable_snd)).norm).inv
  have hSlice : ∀ᵐ r ∂ν,Integrable (fun q : ℝ => F (q,r)) μ := by
    filter_upwards [hIm,ae_restrict_mem measurableSet_Icc] with r hr hrcd
    exact (integral_horizontal_cauchy_slice_le_log_height hR hB (hBound r hrcd) hr).1
  let G := fun r : ℝ => 2+2*|Real.log (R+B+1)|+2*|Real.log (|(ψ r).im|)|
  have hGI : Integrable G ν := by
    have hL := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mp hLog
    exact (integrable_const (2+2*|Real.log (R+B+1)|)).add (hL.const_mul 2)
  have hOuterM : AEStronglyMeasurable (fun r => ∫ q,‖F (q,r)‖ ∂μ) ν :=
    hFM.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hOuter : Integrable (fun r => ∫ q,‖F (q,r)‖ ∂μ) ν := by
    apply hGI.mono' hOuterM
    filter_upwards [hIm,ae_restrict_mem measurableSet_Icc] with r hr hrcd
    have hPos (q : ℝ) : 0 ≤ F (q,r) := inv_nonneg.mpr (norm_nonneg _)
    rw [Real.norm_of_nonneg (integral_nonneg (fun q => norm_nonneg _))]
    simp_rw [Real.norm_of_nonneg (hPos _)]
    exact (integral_horizontal_cauchy_slice_le_log_height hR hB (hBound r hrcd) hr).2
  exact (integrable_prod_iff' hFM.aestronglyMeasurable).mpr ⟨hSlice,hOuter⟩

end
end AggarwalHuang
