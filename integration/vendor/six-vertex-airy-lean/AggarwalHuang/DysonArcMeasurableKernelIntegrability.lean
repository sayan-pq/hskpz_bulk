import AggarwalHuang.DysonContourArcs
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Native contour integrability for bounded measurable kernels and separated principal logarithms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonContourArc.intervalIntegrable_measurable_bounded_integrand
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (K : ℂ → ℂ) (hK : Measurable K) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ r ∈ Icc a b,‖K (U.path r)‖ ≤ M) :
    IntervalIntegrable (fun r => U.velocity r*K (U.path r)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top]
  have hVI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp U.intervalIntegrable_velocity
  have hPath : AEStronglyMeasurable U.path (volume.restrict (Icc a b)) :=
    U.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hKM : AEStronglyMeasurable (fun r => K (U.path r)) (volume.restrict (Icc a b)) :=
    (hK.comp_aemeasurable hPath.aemeasurable).aestronglyMeasurable
  have hPM := hVI.aestronglyMeasurable.mul hKM
  have hEnvelope := hVI.norm.const_mul |M|
  apply hEnvelope.mono' hPM
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change ‖U.velocity r*K (U.path r)‖ ≤ |M| *‖U.velocity r‖
  rw [norm_mul,abs_of_nonneg hM]
  have h := mul_le_mul_of_nonneg_left (hBound r hr) (norm_nonneg (U.velocity r))
  exact h.trans_eq (mul_comm _ _)

theorem DysonContourArc.intervalIntegrable_mul_principalLog_of_separated
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (H : ℂ → ℂ) (hH : Measurable H) (hHC : ContinuousOn H (U.path '' Icc a b))
    (v : ℂ) (hNo : v ∉ U.path '' Icc a b) :
    IntervalIntegrable (fun r => U.velocity r*(H (U.path r)*Complex.log (v-U.path r))) volume a b := by
  have hSep (r : ℝ) (hr : r ∈ Icc a b) : v-U.path r ≠ 0 :=
    sub_ne_zero.mpr (fun he => hNo (he ▸ mem_image_of_mem _ hr))
  have hLogC : ContinuousOn (fun r => Real.log ‖v-U.path r‖) (Icc a b) :=
    (continuousOn_const.sub U.continuousOn_path).norm.log (fun r hr => norm_ne_zero_iff.mpr (hSep r hr))
  have hHC' : ContinuousOn (fun r => H (U.path r)) (Icc a b) :=
    hHC.comp U.continuousOn_path (mapsTo_image _ _)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hHC'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hLogC
  let K := fun z => H z*Complex.log (v-z)
  let M := max A 0*(max B 0+Real.pi)
  have hKM : Measurable K := hH.mul (Complex.measurable_log.comp (measurable_const.sub measurable_id))
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) Real.pi_pos.le)
  have hBound (r : ℝ) (hr : r ∈ Icc a b) : ‖K (U.path r)‖ ≤ M := by
    have hHBound : ‖H (U.path r)‖ ≤ max A 0 := (hA r hr).trans (le_max_left _ _)
    have hLogBound : |Real.log ‖v-U.path r‖| ≤ max B 0 := by
      have h := hB r hr
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have hArg := Complex.abs_arg_le_pi (v-U.path r)
    have hNorm := Complex.norm_le_abs_re_add_abs_im (Complex.log (v-U.path r))
    simp only [Complex.log_re,Complex.log_im] at hNorm
    have hLogNorm : ‖Complex.log (v-U.path r)‖ ≤ max B 0+Real.pi := by
      linarith only [hNorm,hLogBound,hArg]
    change ‖H (U.path r)*Complex.log (v-U.path r)‖ ≤ M
    rw [norm_mul]
    exact mul_le_mul hHBound hLogNorm (norm_nonneg _) (le_max_right _ _)
  exact U.intervalIntegrable_measurable_bounded_integrand hab K hKM hM hBound

end
end AggarwalHuang
