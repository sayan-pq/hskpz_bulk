import AggarwalHuang.DysonArcMeasurableKernelIntegrability

/-! # Reversing a principal-log difference costs at most pi times the bare mass -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem norm_complex_log_neg_le_norm_add_pi (z : ℂ) : ‖Complex.log (-z)‖ ≤ ‖Complex.log z‖+Real.pi := by
  calc
    _ ≤ |(Complex.log (-z)).re|+|(Complex.log (-z)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |(Complex.log z).re|+|Complex.arg (-z)| := by rw [Complex.log_im,Complex.log_re,Complex.log_re,norm_neg]
    _ ≤ _ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_arg_le_pi _)

theorem intervalIntegrable_reverse_log_and_mass_le {a b : ℝ} (hab : a ≤ b)
    (V P : ℝ → ℂ) (hP : ContinuousOn P (Icc a b)) (z₀ : ℂ)
    (hV : IntervalIntegrable V volume a b)
    (hNatural : IntervalIntegrable (fun q => V q*Complex.log (P q-z₀)) volume a b) :
    IntervalIntegrable (fun q => V q*Complex.log (z₀-P q)) volume a b ∧
    (∫ q in a..b,‖V q*Complex.log (z₀-P q)‖) ≤
      (∫ q in a..b,‖V q*Complex.log (P q-z₀)‖)+Real.pi*(∫ q in a..b,‖V q‖) := by
  let μ := volume.restrict (Icc a b)
  have hVI : Integrable V μ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hV
  have hNI : Integrable (fun q => V q*Complex.log (P q-z₀)) μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hNatural
  have hLog : AEStronglyMeasurable (fun q => Complex.log (z₀-P q)) μ :=
    (Complex.measurable_log.comp_aemeasurable (aemeasurable_const.sub
      (hP.aestronglyMeasurable measurableSet_Icc).aemeasurable)).aestronglyMeasurable
  have hPoint (q : ℝ) : ‖V q*Complex.log (z₀-P q)‖ ≤
      ‖V q*Complex.log (P q-z₀)‖+Real.pi*‖V q‖ := by
    have h := norm_complex_log_neg_le_norm_add_pi (P q-z₀)
    rw [show -(P q-z₀)=z₀-P q by ring] at h
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖V q‖*(‖Complex.log (P q-z₀)‖+Real.pi) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  have hMajor : Integrable (fun q => ‖V q*Complex.log (P q-z₀)‖+Real.pi*‖V q‖) μ :=
    hNI.norm.add (hVI.norm.const_mul Real.pi)
  have hRev := hMajor.mono' (hVI.aestronglyMeasurable.mul hLog) (ae_of_all _ hPoint)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hRev,?_⟩
  have hM := integral_mono_ae hRev.norm hMajor (ae_of_all _ hPoint)
  rw [integral_add hNI.norm (hVI.norm.const_mul Real.pi),integral_const_mul] at hM
  simpa only [μ,intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc, Pi.mul_apply] using hM

end
end AggarwalHuang
