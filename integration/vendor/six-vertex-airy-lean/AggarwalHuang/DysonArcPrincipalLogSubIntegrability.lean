import AggarwalHuang.DysonArcMeasurableKernelIntegrability

/-! # Principal logarithms with the native curve in the first subtraction slot -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonContourArc.intervalIntegrable_mul_principalLog_sub_of_separated
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (H : ℂ → ℂ) (hH : Measurable H) (hHC : ContinuousOn H (U.path '' Icc a b))
    (v : ℂ) (hNo : v ∉ U.path '' Icc a b) :
    IntervalIntegrable (fun r => U.velocity r*(H (U.path r)*Complex.log (U.path r-v))) volume a b := by
  have hSep (r : ℝ) (hr : r ∈ Icc a b) : U.path r-v ≠ 0 :=
    sub_ne_zero.mpr (fun he => hNo (he ▸ mem_image_of_mem _ hr))
  have hLogC : ContinuousOn (fun r => Real.log ‖U.path r-v‖) (Icc a b) :=
    (U.continuousOn_path.sub continuousOn_const).norm.log (fun r hr => norm_ne_zero_iff.mpr (hSep r hr))
  have hHC' : ContinuousOn (fun r => H (U.path r)) (Icc a b) :=
    hHC.comp U.continuousOn_path (mapsTo_image _ _)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hHC'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hLogC
  let K := fun z => H z*Complex.log (z-v)
  let M := max A 0*(max B 0+Real.pi)
  have hKM : Measurable K := hH.mul (Complex.measurable_log.comp (measurable_id.sub measurable_const))
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) Real.pi_pos.le)
  have hBound (r : ℝ) (hr : r ∈ Icc a b) : ‖K (U.path r)‖ ≤ M := by
    have hHBound : ‖H (U.path r)‖ ≤ max A 0 := (hA r hr).trans (le_max_left _ _)
    have hLogBound : |Real.log ‖U.path r-v‖| ≤ max B 0 := by
      have h := hB r hr
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have hArg := Complex.abs_arg_le_pi (U.path r-v)
    have hNorm := Complex.norm_le_abs_re_add_abs_im (Complex.log (U.path r-v))
    simp only [Complex.log_re,Complex.log_im] at hNorm
    have hLogNorm : ‖Complex.log (U.path r-v)‖ ≤ max B 0+Real.pi := by
      linarith only [hNorm,hLogBound,hArg]
    change ‖H (U.path r)*Complex.log (U.path r-v)‖ ≤ M
    rw [norm_mul]
    exact mul_le_mul hHBound hLogNorm (norm_nonneg _) (le_max_right _ _)
  exact U.intervalIntegrable_measurable_bounded_integrand hab K hKM hM hBound

end
end AggarwalHuang
