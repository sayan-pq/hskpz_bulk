import AggarwalHuang.DysonArcMeasurableKernelIntegrability
import Mathlib

/-! # Native principal-log integrability along a meromorphic curve, including zeros -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.intervalIntegrable_mul_principalLog_of_meromorphic_path
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hVel : ContinuousOn U.velocity (Icc a b)) (H : ℂ → ℂ) (hH : Measurable H)
    (hHC : ContinuousOn H (U.path '' Icc a b)) (z₀ : ℂ)
    (hMero : MeromorphicOn (fun r => U.path r-z₀) (uIcc a b)) :
    IntervalIntegrable (fun r => U.velocity r*(H (U.path r)*Complex.log (U.path r-z₀))) volume a b := by
  have hWeight : ContinuousOn (fun r => U.velocity r*H (U.path r)) (Icc a b) :=
    hVel.mul (hHC.comp U.continuousOn_path (mapsTo_image _ _))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hWeight
  have hLog := (hMero.intervalIntegrable_log_norm).abs
  have hLogI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hLog
  have hEnvelope : IntegrableOn (fun r => max M 0*(|Real.log ‖U.path r-z₀‖|+Real.pi)) (Icc a b) :=
    (hLogI.add (integrableOn_const (μ:=volume) (s:=Icc a b) (C:=Real.pi) isCompact_Icc.measure_ne_top)).const_mul (max M 0)
  have hPath : AEStronglyMeasurable U.path (volume.restrict (Icc a b)) :=
    U.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hVelM : AEStronglyMeasurable U.velocity (volume.restrict (Icc a b)) :=
    hVel.aestronglyMeasurable measurableSet_Icc
  have hHM : AEStronglyMeasurable (fun r => H (U.path r)) (volume.restrict (Icc a b)) :=
    (hH.comp_aemeasurable hPath.aemeasurable).aestronglyMeasurable
  have hLM : AEStronglyMeasurable (fun r => Complex.log (U.path r-z₀)) (volume.restrict (Icc a b)) :=
    (Complex.measurable_log.comp_aemeasurable (hPath.aemeasurable.sub_const z₀)).aestronglyMeasurable
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr
  apply hEnvelope.mono' (hVelM.mul (hHM.mul hLM))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hWeightBound : ‖U.velocity r*H (U.path r)‖ ≤ max M 0 := (hM r hr).trans (le_max_left _ _)
  have hLogBound : ‖Complex.log (U.path r-z₀)‖ ≤ |Real.log ‖U.path r-z₀‖|+Real.pi := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log (U.path r-z₀))
    simp only [Complex.log_re,Complex.log_im] at h
    exact h.trans (add_le_add_right (Complex.abs_arg_le_pi _) _)
  change ‖U.velocity r*(H (U.path r)*Complex.log (U.path r-z₀))‖ ≤ _
  rw [←mul_assoc,norm_mul]
  exact mul_le_mul hWeightBound hLogBound (norm_nonneg _) (le_max_right _ _)

end
end AggarwalHuang
