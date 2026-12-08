import AggarwalHuang.DysonLeftGraphCountHolomorphic

/-! # Exact count-transform agreement on the genuine common left domain -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem dysonGraphCountIntegrand_eq_on_common_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G₁ G₂ : VerticalGraph) {B₁ B₂ M₁ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hV₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hV₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂) {z : ℂ}
    (hLeft₁ : z.re < (G₁.path z.im).re) (hLeft₂ : z.re < (G₂.path z.im).re) :
    dysonGraphCountIntegrand x t E G₁ z=dysonGraphCountIntegrand x t E G₂ z := by
  rw [dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E (z.re+1) G₁ hB₁ hV₁ hM₁ hLeft₁ (by linarith),
    dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E (z.re+1) G₂ hB₂ hV₂ hM₂ hLeft₂ (by linarith)]

theorem dysonGraphCountIntegrand_difference_eq_fixed_graph_on_common_left {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G₁ G₂ : VerticalGraph)
    {B₁ B₂ M₁ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hV₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hV₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂) {z : ℂ}
    (hLeft₁ : z.re < (G₁.path z.im).re) (hLeft₂ : z.re < (G₂.path z.im).re) :
    dysonGraphCountIntegrand x t a G₁ z-dysonGraphCountIntegrand x t b G₂ z=
      dysonGraphCountIntegrand x t a G₂ z-dysonGraphCountIntegrand x t b G₂ z := by
  rw [dysonGraphCountIntegrand_eq_on_common_left x ht a G₁ G₂ hB₁ hV₁ hM₁ hB₂ hV₂ hM₂ hLeft₁ hLeft₂]

end
end AggarwalHuang
