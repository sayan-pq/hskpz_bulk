import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Indicator

/-! # The same native product measure and its globally extended absolute mass -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem native_product_integrable_and_norm_eq_indicator {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (F : ℝ × ℝ → ℂ)
    (hI : Integrable ((s ×ˢ t).indicator F) ((volume : Measure ℝ).prod volume)) :
    Integrable F ((volume.restrict s).prod (volume.restrict t)) ∧
      (∫ p,‖F p‖ ∂(volume.restrict s).prod (volume.restrict t))=
        ∫ p,‖(s ×ˢ t).indicator F p‖ ∂((volume : Measure ℝ).prod volume) := by
  constructor
  · rw [Measure.prod_restrict]
    exact (integrable_indicator_iff (hs.prod ht)).mp hI
  · rw [Measure.prod_restrict,←integral_indicator (hs.prod ht)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ s ×ˢ t <;> simp only [Set.indicator,hp,if_true,if_false,norm_zero]

end
end AggarwalHuang
