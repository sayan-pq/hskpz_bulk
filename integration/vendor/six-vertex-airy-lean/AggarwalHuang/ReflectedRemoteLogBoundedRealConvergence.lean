import AggarwalHuang.ReflectedRemoteLogUniformBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Remote reflected logarithms on a curve with bounded real projection -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem reflected_remote_log_bounded_real_l1_tendsto_zero
    {α β : Type*} {l : Filter α} [l.IsCountablyGenerated] [MeasurableSpace β] {μ : Measure β}
    (H V : β → ℂ) (hH : Integrable H μ) (hV : Measurable V) (B : ℝ)
    (hVBound : ∀ᵐ r ∂μ,|(V r).re| ≤ B) (hNonreal : ∀ᵐ r ∂μ,(V r).im ≠ 0)
    (Z : α → ℂ) (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) :
    let K := fun q r => H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))
    (∀ᶠ q in l,Integrable (K q) μ) ∧
    Tendsto (fun q => ∫ r,‖K q r‖ ∂μ) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r,K q r ∂μ) l (𝓝 0) := by
  intro K
  have hKM (q : α) : AEStronglyMeasurable (K q) μ := by
    have hLog : Measurable (fun r => Complex.log (V r-Z q)-Complex.log (V r-conj (Z q))) := by
      exact (Complex.measurable_log.comp (hV.sub measurable_const)).sub
        (Complex.measurable_log.comp (hV.sub measurable_const))
    exact hH.aestronglyMeasurable.mul hLog.aestronglyMeasurable
  have hAbs : Tendsto (fun q => |(Z q).im|) l (𝓝 0) := by simpa only [abs_zero] using hHeight.abs
  have hBound : ∀ᶠ q in l,∀ᵐ r ∂μ,‖K q r‖ ≤ 9*‖H r‖ := by
    filter_upwards [hReal.eventually_ge_atTop (max 2 (2*B)),
      hAbs.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with q hFar hY
    filter_upwards [hVBound] with r hVB
    have hF : 2 ≤ |(Z q).re| := (le_max_left _ _).trans hFar
    have hRe : |(V r).re| ≤ |(Z q).re|/2 := by
      have h := (le_max_right (2:ℝ) (2*B)).trans hFar
      linarith only [h,hVB]
    have hLog := norm_reflected_remote_log_difference_le_nine_of_half_real_gap hF hY hRe
    change ‖H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hLog (norm_nonneg _)).trans_eq (by ring)
  have hPoint : ∀ᵐ r ∂μ,Tendsto (fun q => K q r) l (𝓝 0) := by
    filter_upwards [hNonreal] with r hr
    have hLog := tendsto_reflected_remote_log_difference_of_real_height_ends Z hReal hHeight (V r) hr
    simpa only [mul_zero] using (tendsto_const_nhds (x:=H r)).mul hLog
  have hMass := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=fun q r => ‖K q r‖) (f:=fun _ => (0:ℝ)) (fun r => 9*‖H r‖)
    (Eventually.of_forall fun q => (hKM q).norm)
    (hBound.mono fun q hQ => hQ.mono fun r hr => by simpa only [Real.norm_eq_abs,abs_norm] using hr)
    (hH.norm.const_mul 9)
    (hPoint.mono fun r hr => by simpa only [norm_zero] using hr.norm)
  simp only [integral_zero] at hMass
  refine ⟨hBound.mono (fun q hQ => (hH.norm.const_mul 9).mono' (hKM q) hQ),hMass,?_⟩
  exact squeeze_zero_norm' (Eventually.of_forall fun q => norm_integral_le_integral_norm (K q)) hMass

end
end AggarwalHuang
