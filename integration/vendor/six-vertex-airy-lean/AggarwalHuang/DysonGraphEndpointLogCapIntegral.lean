import AggarwalHuang.DysonGraphEndpointLogCapPoint
import AggarwalHuang.DysonGraphCountCauchyReciprocity

/-! # Genuine endpoint-log integrability on both closing cap orientations -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonGraphEndpointLogCapKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (G : VerticalGraph) (U : ℝ) (z₀ : ℂ) (e f : Bool) (y : ℝ) : ℂ :=
  dysonConjugateIf e I*dysonGraphCountIntegrand x t E G (dysonConjugateIf e (verticalLinePoint U y))*
    Complex.log (dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀)

theorem measurable_dysonGraphEndpointLogCapKernel {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (G : VerticalGraph) (U : ℝ) (z₀ : ℂ) (e f : Bool) :
    Measurable (dysonGraphEndpointLogCapKernel x t E G U z₀ e f) := by
  have hH := measurable_dysonGraphCountIntegrand x t E G
  have he := (continuous_dysonConjugateIf e).measurable
  unfold dysonGraphEndpointLogCapKernel verticalLinePoint
  fun_prop

theorem dyson_graph_endpointLog_cap_integrable_integral_norm_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A h : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|) (hFarE : |E|+1 ≤ |U|)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ q,|(G.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (z₀ : ℂ) (hFar : 2*(B+1+‖z₀‖+Real.pi) ≤ |U|) (hh : 0 ≤ h) (hhOne : h ≤ 1) (e f : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    let C := ∫ q : ℝ,‖G.velocity q*deriv F (G.path q)‖
    let K := dysonGraphEndpointLogCapKernel x t E G U z₀ e f
    IntegrableOn K (Icc (0:ℝ) h) volume ∧
      (∫ y in Icc (0:ℝ) h,‖K y‖) ≤ 3*C*h ∧
      IntervalIntegrable K volume 0 h ∧ ‖∫ y in (0:ℝ)..h,K y‖ ≤ 3*C*h := by
  intro F C K
  have hMeas : AEStronglyMeasurable K (volume.restrict (Icc (0:ℝ) h)) :=
    (measurable_dysonGraphEndpointLogCapKernel x t E G U z₀ e f).aestronglyMeasurable
  have hPoint (y : ℝ) (hy : y ∈ Icc (0:ℝ) h) : ‖K y‖ ≤ 3*C := by
    apply norm_dyson_graph_endpointLog_reflected_cap_le_three_mass x ht E U A y
      hSource hFarSource hFarE G hB hVel hM z₀ hFar
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans hhOne
  have hConst : IntegrableOn (fun _ : ℝ => 3*C) (Icc (0:ℝ) h) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hI : IntegrableOn K (Icc (0:ℝ) h) volume := hConst.mono' hMeas
    ((ae_restrict_mem measurableSet_Icc).mono hPoint)
  have hCompare := integral_mono_ae hI.norm hConst ((ae_restrict_mem measurableSet_Icc).mono hPoint)
  have hExact : (∫ _ : ℝ in Icc (0:ℝ) h,3*C)=3*C*h := by
    rw [integral_const]
    simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_real_Icc_of_le hh,sub_zero,smul_eq_mul]
    ring
  have hMass := hCompare.trans_eq hExact
  have hInterval : IntervalIntegrable K volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh enorm_ne_top).mpr hI
  refine ⟨hI,hMass,hInterval,?_⟩
  rw [intervalIntegral.integral_of_le hh,←integral_Icc_eq_integral_Ioc]
  exact (norm_integral_le_integral_norm _).trans hMass

end
end AggarwalHuang
