import AggarwalHuang.ReflectedRemoteLogUniformBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence on a growing core for reflected endpoint logarithms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def reflectedRemoteLogCoreKernel {α : Type*} (H V : ℝ → ℂ)
    (Z : α → ℂ) (B : ℝ) (q : α) (r : ℝ) : ℂ :=
  (Iic (|(Z q).re|/2-B)).indicator
    (fun s => H s*(Complex.log (V s-Z q)-Complex.log (V s-conj (Z q)))) r

theorem reflected_remote_log_core_l1_tendsto_zero
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {μ : Measure ℝ}
    (H V : ℝ → ℂ) (hH : Integrable H μ) (hV : Measurable V)
    (B : ℝ) (hVBound : ∀ᵐ r ∂μ,‖V r‖ ≤ B+r)
    (hNonreal : ∀ᵐ r ∂μ,(V r).im ≠ 0) (Z : α → ℂ)
    (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) :
    (∀ᶠ q in l,Integrable (reflectedRemoteLogCoreKernel H V Z B q) μ) ∧
    Tendsto (fun q => ∫ r,‖reflectedRemoteLogCoreKernel H V Z B q r‖ ∂μ) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r,reflectedRemoteLogCoreKernel H V Z B q r ∂μ) l (𝓝 0) := by
  let K := reflectedRemoteLogCoreKernel H V Z B
  have hKM (q : α) : AEStronglyMeasurable (K q) μ := by
    have hLog : Measurable (fun r => Complex.log (V r-Z q)-Complex.log (V r-conj (Z q))) := by
      exact (Complex.measurable_log.comp (hV.sub measurable_const)).sub
        (Complex.measurable_log.comp (hV.sub measurable_const))
    exact (hH.aestronglyMeasurable.mul hLog.aestronglyMeasurable).indicator measurableSet_Iic
  have hAbs : Tendsto (fun q => |(Z q).im|) l (𝓝 0) := by simpa only [abs_zero] using hHeight.abs
  have hBound : ∀ᶠ q in l,∀ᵐ r ∂μ,‖K q r‖ ≤ 9*‖H r‖ := by
    filter_upwards [hReal.eventually_ge_atTop 2,
      hAbs.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with q hFar hY
    filter_upwards [hVBound] with r hVB
    by_cases hr : r ∈ Iic (|(Z q).re|/2-B)
    · have hRe : |(V r).re| ≤ |(Z q).re|/2 := by
        have h := Complex.abs_re_le_norm (V r)
        change r ≤ |(Z q).re|/2-B at hr
        linarith only [h,hVB,hr]
      have hLog := norm_reflected_remote_log_difference_le_nine_of_half_real_gap hFar hY hRe
      change ‖(Iic (|(Z q).re|/2-B)).indicator
        (fun s => H s*(Complex.log (V s-Z q)-Complex.log (V s-conj (Z q)))) r‖ ≤ _
      rw [Set.indicator_of_mem hr,norm_mul]
      exact (mul_le_mul_of_nonneg_left hLog (norm_nonneg (H r))).trans_eq (by ring)
    · change ‖(Iic (|(Z q).re|/2-B)).indicator
        (fun s => H s*(Complex.log (V s-Z q)-Complex.log (V s-conj (Z q)))) r‖ ≤ _
      rw [Set.indicator_of_notMem hr,norm_zero]
      positivity
  have hPoint : ∀ᵐ r ∂μ,Tendsto (fun q => K q r) l (𝓝 0) := by
    filter_upwards [hNonreal] with r hr
    have hLog := tendsto_reflected_remote_log_difference_of_real_height_ends Z hReal hHeight (V r) hr
    have h := (tendsto_const_nhds (x:=H r)).mul hLog
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hReal.eventually_ge_atTop (2*(B+r))] with q hFar
    symm
    apply Set.indicator_of_mem
    change r ≤ |(Z q).re|/2-B
    linarith only [hFar]
  have hMass := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=fun q r => ‖K q r‖) (f:=fun _ => (0:ℝ)) (fun r => 9*‖H r‖)
    (Eventually.of_forall fun q => (hKM q).norm)
    (hBound.mono fun q hQ => hQ.mono fun r hr => by simpa only [Real.norm_eq_abs,abs_norm] using hr)
    (hH.norm.const_mul 9)
    (hPoint.mono fun r hr => by simpa only [norm_zero] using hr.norm)
  simp only [integral_zero] at hMass
  refine ⟨?_,hMass,?_⟩
  · exact hBound.mono fun q hQ => (hH.norm.const_mul 9).mono' (hKM q) hQ
  · apply squeeze_zero_norm' (Eventually.of_forall fun q => norm_integral_le_integral_norm (K q)) hMass

end
end AggarwalHuang
