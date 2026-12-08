import AggarwalHuang.DysonSimplePoleBranchDefect
import AggarwalHuang.DysonArcBranchDefectReciprocity
import AggarwalHuang.DysonArcMeasurableKernelIntegrability

/-! # Native one-pole transforms and their genuine branch defects are Borel measurable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem DysonContourArc.measurable_simplePole_integral {a b : ℝ}
    (hab : a ≤ b) (U : DysonContourArc a b) :
    Measurable (fun z : ℂ => U.integral (fun w => (w-z)⁻¹)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hVel : AEStronglyMeasurable U.velocity μ := U.intervalIntegrable_velocity.1.aestronglyMeasurable
  let V := hVel.mk U.velocity
  let P := (Icc a b).piecewise U.path (fun _ => (0:ℂ))
  have hP : Measurable P := U.continuousOn_path.measurable_piecewise continuousOn_const measurableSet_Icc
  let K (p : ℂ × ℝ) := V p.2*(P p.2-p.1)⁻¹
  have hK : Measurable K := (hVel.stronglyMeasurable_mk.measurable.comp measurable_snd).mul
    ((hP.comp measurable_snd).sub measurable_fst).inv
  have hM : Measurable (fun z : ℂ => ∫ q,K (z,q) ∂μ) :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEq : (fun z : ℂ => U.integral (fun w => (w-z)⁻¹))=(fun z : ℂ => ∫ q,K (z,q) ∂μ) := by
    funext z
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [hVel.ae_eq_mk,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc a b) measurableSet_Ioc] with q hq hqJ
    have hqC : q ∈ Icc a b := ⟨hqJ.1.le,hqJ.2⟩
    simp only [K,P,piecewise_eq_of_mem _ _ _ hqC]
    exact congrArg (fun w => w*(U.path q-z)⁻¹) hq
  rw [hEq]
  exact hM

theorem measurable_nativeSimplePoleLogDefect {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) : Measurable (nativeSimplePoleLogDefect U) :=
  (U.measurable_simplePole_integral hab).sub
    ((Complex.measurable_log.comp (measurable_id.sub measurable_const)).sub
      (Complex.measurable_log.comp (measurable_id.sub measurable_const)))

theorem measurable_nativeReflectedSimplePoleLogDefect {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) : Measurable (nativeReflectedSimplePoleLogDefect U) :=
  ((U.measurable_simplePole_integral hab).sub (U.conjugate.measurable_simplePole_integral hab)).sub
    (((Complex.measurable_log.comp (measurable_id.sub measurable_const)).sub
      (Complex.measurable_log.comp (measurable_id.sub measurable_const))).sub
      ((Complex.measurable_log.comp (measurable_id.sub measurable_const)).sub
        (Complex.measurable_log.comp (measurable_id.sub measurable_const))))

theorem DysonContourArc.measurable_kernel_interior_bound_integrable_norm_le
    {a b M : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (K : ℂ → ℂ) (hK : Measurable K)
    (hBound : ∀ q ∈ Ioo a b,‖K (U.path q)‖ ≤ M) :
    IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume a b ∧
      (∫ q in a..b,‖U.velocity q*K (U.path q)‖) ≤ M*(∫ q in a..b,‖U.velocity q‖) := by
  have hVI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp U.intervalIntegrable_velocity
  have hPath : AEStronglyMeasurable U.path (volume.restrict (Icc a b)) :=
    U.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hKM : AEStronglyMeasurable (fun q => K (U.path q)) (volume.restrict (Icc a b)) :=
    (hK.comp_aemeasurable hPath.aemeasurable).aestronglyMeasurable
  have hInside : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Icc a b),q ∈ Ioo a b := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hI : IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr
    apply (hVI.norm.const_mul M).mono' (hVI.aestronglyMeasurable.mul hKM)
    filter_upwards [hInside] with q hq
    change ‖U.velocity q*K (U.path q)‖ ≤ M*‖U.velocity q‖
    rw [norm_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hBound q hq) (norm_nonneg _)
  refine ⟨hI,?_⟩
  calc
    (∫ q in a..b,‖U.velocity q*K (U.path q)‖) ≤ ∫ q in a..b,M*‖U.velocity q‖ :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab hI.norm
        (U.intervalIntegrable_velocity.norm.const_mul M) (fun q hq => by
          rw [norm_mul,mul_comm M]
          exact mul_le_mul_of_nonneg_left (hBound q hq) (norm_nonneg _))
    _ = M*(∫ q in a..b,‖U.velocity q‖) := intervalIntegral.integral_const_mul _ _

end
end AggarwalHuang
