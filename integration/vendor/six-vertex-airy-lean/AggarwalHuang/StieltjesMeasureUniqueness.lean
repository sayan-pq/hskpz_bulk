import AggarwalHuang.StieltjesConvolutionMass
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness of a finite measure from its Stieltjes transform
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

private def spectralPoissonKernel (η t x : ℝ) : ℝ := η/((x-t)^2+η^2)

private theorem spectralPoissonKernel_nonneg {η : ℝ} (hη : 0 < η) (t x : ℝ) :
    0 ≤ spectralPoissonKernel η t x := by unfold spectralPoissonKernel; positivity

private theorem continuous_spectralPoissonKernel {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : ℝ × ℝ => spectralPoissonKernel η p.1 p.2) := by
  unfold spectralPoissonKernel
  exact continuous_const.div (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
    (fun p => by
      change (p.2 - p.1)^2 + η^2 ≠ 0
      positivity)

private theorem integral_Iic_spectralPoissonKernel {η : ℝ} (hη : 0 < η) (a x : ℝ) :
    IntegrableOn (fun t => spectralPoissonKernel η t x) (Iic a) ∧
    (∫ t in Iic a, spectralPoissonKernel η t x) = Real.arctan ((a-x)/η)+Real.pi/2 := by
  let f (t : ℝ) := spectralPoissonKernel η t x
  let F (t : ℝ) := Real.arctan ((t-x)/η)
  let P (t : ℝ) := (t, x)
  have hP : Continuous P := continuous_id.prodMk continuous_const
  have hf : Continuous f := by
    change Continuous ((fun p : ℝ × ℝ => spectralPoissonKernel η p.1 p.2) ∘ P)
    exact (continuous_spectralPoissonKernel hη).comp hP
  have hD (t : ℝ) : HasDerivAt F (f t) t := by
    have h := (Real.hasDerivAt_arctan' ((t-x)/η)).comp t (((hasDerivAt_id t).sub_const x).div_const η)
    convert h using 1
    · rfl
    · unfold f spectralPoissonKernel
      field_simp [hη.ne']
      ring
  have hBot : Tendsto F atBot (𝓝 (-(Real.pi/2))) := by
    apply (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
    have h : Tendsto (fun t : ℝ => t-x) atBot atBot := tendsto_atBot_add_const_right _ (-x) (by exact tendsto_id)
    simpa only [div_eq_mul_inv] using h.atBot_mul_const (inv_pos.mpr hη)
  have hFTC (t : ℝ) : (∫ u in t..a, f u) = F a-F t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (hf.intervalIntegrable t a)
  have hI : IntegrableOn f (Iic a) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_tendsto (F a+Real.pi/2) a
      (a := id) (fun t => (hf.intervalIntegrable t a).1) tendsto_id
    have hN : (fun t => ‖f t‖) = f := funext fun t =>
      Real.norm_of_nonneg (spectralPoissonKernel_nonneg hη _ _)
    simp_rw [hN,id,hFTC]
    simpa only [sub_neg_eq_add] using hBot.const_sub (F a)
  refine ⟨hI,?_⟩
  simpa only [F,sub_neg_eq_add] using
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hD t) hI hBot

private theorem integral_Iic_stieltjesTransform_im
    (μ : Measure ℝ) [IsFiniteMeasure μ] {η : ℝ} (hη : 0 < η) (a : ℝ) :
    (∫ t in Iic a, (stieltjesTransform μ (stieltjesSpectralPoint t η)).im) =
      ∫ x, (Real.arctan ((a-x)/η)+Real.pi/2) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Iic a)
  let f (t x : ℝ) := spectralPoissonKernel η t x
  have hInt : Integrable (Function.uncurry f) (ν.prod μ) := by
    apply (integrable_prod_iff' (continuous_spectralPoissonKernel hη).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (integral_Iic_spectralPoissonKernel hη a x).1,?_⟩
    have h (x : ℝ) : (∫ t, ‖f t x‖ ∂ν) = Real.arctan ((a-x)/η)+Real.pi/2 := by
      have hn (t : ℝ) : ‖f t x‖ = f t x := Real.norm_of_nonneg (spectralPoissonKernel_nonneg hη t x)
      simp_rw [hn]
      exact (integral_Iic_spectralPoissonKernel hη a x).2
    change Integrable (fun x : ℝ => ∫ t, ‖f t x‖ ∂ν) μ
    simp_rw [h]
    have hC : Continuous (fun x : ℝ => Real.arctan ((a-x)/η)+Real.pi/2) :=
      (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _)).add continuous_const
    apply (integrable_const Real.pi).mono' hC.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (by linarith only [Real.neg_pi_div_two_lt_arctan ((a-x)/η)])]
    linarith only [Real.arctan_lt_pi_div_two ((a-x)/η)]
  have him (t : ℝ) : (stieltjesTransform μ (stieltjesSpectralPoint t η)).im = ∫ x, f t x ∂μ := by
    rw [stieltjesTransform_im μ (by simpa using hη),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,
      f,spectralPoissonKernel,div_eq_mul_inv]
  simp_rw [him]
  rw [integral_integral_swap hInt]
  exact integral_congr_ae (ae_of_all _ fun x => (integral_Iic_spectralPoissonKernel hη a x).2)

private theorem tendsto_integral_stieltjes_arctan_cdf
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun s : ℝ => ∫ x, (Real.arctan ((a-x)*s^2+s)+Real.pi/2) ∂μ)
      atTop (𝓝 (Real.pi*μ.real (Iic a))) := by
  have hI : (∫ x, (Iic a).indicator (fun _ => Real.pi) x ∂μ) = Real.pi*μ.real (Iic a) := by
    rw [integral_indicator measurableSet_Iic,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_comm]
  rw [← hI]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi) ?_ ?_ (integrable_const _) ?_
  · apply Eventually.of_forall
    intro s
    have hC : Continuous (fun x : ℝ => Real.arctan ((a-x)*s^2+s)+Real.pi/2) :=
      (Real.continuous_arctan.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add continuous_const)).add continuous_const
    exact hC.aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by linarith only [Real.neg_pi_div_two_lt_arctan ((a-x)*s^2+s)])]
      linarith only [Real.arctan_lt_pi_div_two ((a-x)*s^2+s)]
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ≤ a
    · have hT : Tendsto (fun s : ℝ => (a-x)*s^2+s) atTop atTop :=
        tendsto_atTop_mono (fun s => by
          change s ≤ (a-x)*s^2+s
          linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg s)]) tendsto_id
      have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hT
      rw [indicator_of_mem (show x ∈ Iic a from hx)]
      simpa only [Function.comp_apply,show Real.pi/2+Real.pi/2 = Real.pi by ring] using h.add_const (Real.pi/2)
    · have hXA : 0 < x-a := sub_pos.mpr (lt_of_not_ge hx)
      have hT : Tendsto (fun s : ℝ => (a-x)*s^2+s) atTop atBot := by
        apply tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_id)
        filter_upwards [eventually_ge_atTop (2/(x-a))] with s hs
        have hs₀ : 0 ≤ s := (by positivity : 0 ≤ 2/(x-a)).trans hs
        have he : 2 ≤ s*(x-a) := (div_le_iff₀ hXA).mp hs
        have hm := mul_le_mul_of_nonneg_left he hs₀
        change (a-x)*s^2+s ≤ -s
        nlinarith only [hm]
      have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hT
      rw [indicator_of_notMem (show x ∉ Iic a from hx)]
      simpa only [Function.comp_apply,neg_add_cancel] using h.add_const (Real.pi/2)

/-- The upper half-plane Stieltjes transform determines every finite Borel measure on ℝ. -/
theorem measure_eq_of_stieltjesTransform_eq
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → stieltjesTransform μ z = stieltjesTransform ν z) : μ = ν := by
  apply Measure.ext_of_Iic μ ν
  intro a
  have hEq : (fun s : ℝ => ∫ x, (Real.arctan ((a-x)*s^2+s)+Real.pi/2) ∂μ) =ᶠ[atTop]
      (fun s : ℝ => ∫ x, (Real.arctan ((a-x)*s^2+s)+Real.pi/2) ∂ν) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    let η := (s^2)⁻¹
    have hη : 0 < η := by dsimp [η]; positivity
    have he (x : ℝ) : (a-x)*s^2+s = (a+s⁻¹-x)/η := by
      dsimp [η]
      field_simp [hs.ne']
      ring
    simp_rw [he,← integral_Iic_stieltjesTransform_im μ hη,← integral_Iic_stieltjesTransform_im ν hη]
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg Complex.im (h _ (by simpa using hη))
  have hLim := tendsto_nhds_unique ((tendsto_integral_stieltjes_arctan_cdf μ a).congr' hEq)
    (tendsto_integral_stieltjes_arctan_cdf ν a)
  have hM := congrArg ENNReal.ofReal (mul_left_cancel₀ Real.pi_ne_zero hLim)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top ν _)] using hM

/-- Equation (4.8) determines the constructed semicircle convolution uniquely. -/
theorem eq_semicircleFreeConvolutionMeasure_of_stieltjes_characteristic
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0)
    {τ R : ℝ} (hτ : 0 < τ) (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R)
    (hν : ∀ w : ℂ, 0 < w.im → 0 < (stieltjesCharacteristic μ τ w).im →
      stieltjesTransform ν (stieltjesCharacteristic μ τ w) = stieltjesTransform μ w) :
    ν = semicircleFreeConvolutionMeasure μ hμ hτ := by
  letI := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  apply measure_eq_of_stieltjesTransform_eq
  intro z hz
  let w := stieltjesSubordination μ hμ hτ z
  have hw : 0 < w.im := stieltjesSubordination_im_pos μ hμ hτ hz
  have he : stieltjesCharacteristic μ τ w = z := stieltjesCharacteristic_subordination_eq μ hμ hτ hz.le
  have hF : 0 < (stieltjesCharacteristic μ τ w).im := he.symm ▸ hz
  rw [← he,hν w hw hF,stieltjesTransform_semicircleFreeConvolutionMeasure_characteristic μ hμ hτ hR hw hF]

end

end AggarwalHuang
