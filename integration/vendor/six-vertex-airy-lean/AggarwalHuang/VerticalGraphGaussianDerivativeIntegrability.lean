import AggarwalHuang.DysonGraphCountExtension

/-!
# Integrable Gaussian derivatives on the actual bounded vertical graph
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem integrable_verticalGraph_deriv_gaussianInverseHeat (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) :
    Integrable (fun y : ℝ => γ.velocity y*deriv (gaussianInverseHeatIntegrand p t E) (γ.path y)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hBound 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hVelocity 0)
  let q := gaussianInverseHeatDerivativePolynomial p t E
  obtain ⟨g,hg,-,-,hStrip⟩ := exists_gaussianInverseHeatIntegrand_strip_bound q ht E (-B) B
  have hCoord (y : ℝ) : verticalLinePoint (γ.path y).re y=γ.path y := by
    apply Complex.ext
    · exact verticalLinePoint_re _ _
    · simpa only [verticalLinePoint_im] using (γ.im_path y).symm
  have hMeas : AEStronglyMeasurable
      (fun y : ℝ => γ.velocity y*deriv (gaussianInverseHeatIntegrand p t E) (γ.path y)) volume :=
    hVel.mul (((continuous_gaussianInverseHeatIntegrand_deriv p t E).comp γ.continuous_path).aestronglyMeasurable)
  apply (hg.const_mul M).mono' hMeas
  exact ae_of_all _ fun y => by
    have hRange : (γ.path y).re ∈ uIcc (-B) B := by
      rw [uIcc_of_le (by linarith only [hB] : -B ≤ B)]
      exact abs_le.mp (hBound y)
    have h := hStrip (γ.path y).re hRange y
    change ‖gaussianInverseHeatIntegrand q t E (verticalLinePoint (γ.path y).re y)‖ ≤ g y at h
    rw [hCoord] at h
    rw [norm_mul,deriv_gaussianInverseHeatIntegrand_eq p ht E]
    exact mul_le_mul (hVelocity y) h (norm_nonneg _) hM

theorem integrable_and_norm_integral_curvePole_le {G W : ℝ → ℂ}
    (hG : Integrable G) (hW : Continuous W) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ y : ℝ,δ ≤ ‖W y-z‖) :
    Integrable (fun y : ℝ => G y/(W y-z)) ∧
      ‖∫ y : ℝ,G y/(W y-z)‖ ≤ (∫ y : ℝ,‖G y‖)/δ := by
  have hPoint (y : ℝ) : ‖G y/(W y-z)‖ ≤ ‖G y‖/δ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hSep y)
  have hMeas : AEStronglyMeasurable (fun y : ℝ => G y/(W y-z)) volume :=
    (hG.aestronglyMeasurable.aemeasurable.div
      (hW.sub continuous_const).aemeasurable).aestronglyMeasurable
  have hDom := hG.norm.div_const δ
  have hInt := hDom.mono' hMeas (ae_of_all _ hPoint)
  have hNorm := norm_integral_le_of_norm_le hDom (ae_of_all _ hPoint)
  rw [integral_div] at hNorm
  exact ⟨hInt,hNorm⟩

end

end AggarwalHuang
