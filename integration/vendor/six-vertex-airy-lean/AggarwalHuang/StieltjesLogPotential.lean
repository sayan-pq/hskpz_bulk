import AggarwalHuang.StieltjesConvolutionIdentification
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A logarithmic primitive of the Stieltjes transform
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesLogPotential (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, Complex.log (z-(x:ℂ)) ∂μ

theorem integrable_stieltjesLogKernel (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun x : ℝ => Complex.log (z-(x:ℂ))) μ := by
  have hC : Continuous (fun x : ℝ => Complex.log (z-(x:ℂ))) :=
    (continuous_const.sub Complex.continuous_ofReal).clog (fun x => by
      rw [Complex.mem_slitPlane_iff]
      right
      simpa only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, sub_zero] using hz.ne')
  have hI := hC.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := -R) (b := R))
  have hRest : μ.restrict (Icc (-R) R) = μ :=
    Measure.restrict_eq_self_of_ae_mem (hR.mono fun _ h => abs_le.mp h)
  rwa [IntegrableOn,hRest] at hI

theorem hasDerivAt_stieltjesLogPotential (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (stieltjesLogPotential μ) (-stieltjesTransform μ z) z := by
  let b := z.im/2
  have hb : 0 < b := half_pos hz
  have hBall (w : ℂ) (hw : w ∈ Metric.ball z b) : b ≤ w.im := by
    have h := (Complex.abs_im_le_norm (w-z)).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hw)
    rw [Complex.sub_im,abs_lt] at h
    have he : 2*b = z.im := by dsimp only [b]; ring
    linarith only [h.1,he]
  have hMeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun x : ℝ => Complex.log (w-(x:ℂ))) μ :=
    Eventually.of_forall fun w => Complex.measurable_log.comp (measurable_const.sub Complex.measurable_ofReal)
      |>.aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (fun x : ℝ => (z-(x:ℂ))⁻¹) μ :=
    ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable
  have hBound : ∀ᵐ x : ℝ ∂μ, ∀ w ∈ Metric.ball z b, ‖(w-(x:ℂ))⁻¹‖ ≤ b⁻¹ :=
    ae_of_all _ fun x w hw => by
      have hw₀ : 0 < w.im := hb.trans_le (hBall w hw)
      have hN : b ≤ ‖w-(x:ℂ)‖ := (hBall w hw).trans (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hw₀] using
          (Complex.abs_im_le_norm (w-(x:ℂ))))
      rw [norm_inv]
      exact (inv_le_inv₀ (hb.trans_le hN) hb).mpr hN
  have hD : ∀ᵐ x : ℝ ∂μ, ∀ w ∈ Metric.ball z b,
      HasDerivAt (fun w : ℂ => Complex.log (w-(x:ℂ))) ((w-(x:ℂ))⁻¹) w := by
    refine ae_of_all _ fun x w hw => ?_
    have hSlit : w-(x:ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hb.trans_le (hBall w hw)).ne'
    simpa only [Function.comp_def, id_eq, mul_one] using (Complex.hasDerivAt_log hSlit).comp w ((hasDerivAt_id w).sub_const (x:ℂ))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hb) hMeas
    (integrable_stieltjesLogKernel μ hR hz) hMeas' hBound (integrable_const b⁻¹) hD).2
  convert h using 1
  · rfl
  · simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one,← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change -((x:ℂ)-z)⁻¹ = (z-(x:ℂ))⁻¹
    rw [← neg_sub (x:ℂ) z,inv_neg]

end
end AggarwalHuang
