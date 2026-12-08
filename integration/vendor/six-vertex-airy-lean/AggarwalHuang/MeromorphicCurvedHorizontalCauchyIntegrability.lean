import AggarwalHuang.CurvedHorizontalCauchyIntegrability
import Mathlib

/-! # Real-meromorphic heights give finite Cauchy L1 through isolated crossings -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 1200000

theorem integrable_curved_horizontal_cauchy_of_meromorphic_im
    {R c d : ℝ} (hR : 0 ≤ R) (hcd : c ≤ d) (ψ : ℝ → ℂ)
    (hψ : Measurable ψ) (hCont : ContinuousOn ψ (Icc c d))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(ψ r).im ≠ 0)
    (hMero : MeromorphicOn (fun r => (ψ r).im) (uIcc c d)) :
    Integrable (fun p : ℝ × ℝ => ‖(p.1:ℂ)-ψ p.2‖⁻¹)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc c d))) := by
  apply integrable_curved_horizontal_cauchy_of_log_height hR hcd ψ hψ hCont hIm
  simpa only [Function.comp_def,Real.log_abs] using hMero.intervalIntegrable_log.abs

theorem integrable_curved_horizontal_cauchy_dominated_of_meromorphic_im
    {R c d A : ℝ} (hR : 0 ≤ R) (hcd : c ≤ d) (ψ : ℝ → ℂ)
    (hψ : Measurable ψ) (hCont : ContinuousOn ψ (Icc c d))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(ψ r).im ≠ 0)
    (hMero : MeromorphicOn (fun r => (ψ r).im) (uIcc c d))
    (F : ℝ × ℝ → ℂ)
    (hFM : AEStronglyMeasurable F
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc c d))))
    (hDom : ∀ᵐ p ∂((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc c d))),
      ‖F p‖ ≤ A*‖(p.1:ℂ)-ψ p.2‖⁻¹) :
    Integrable F ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc c d))) :=
  ((integrable_curved_horizontal_cauchy_of_meromorphic_im hR hcd ψ hψ hCont hIm hMero).const_mul A).mono' hFM hDom

end
end AggarwalHuang
