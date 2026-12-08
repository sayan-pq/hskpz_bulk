import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Extending an integral bound where the integrand vanishes -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_integral_norm_le_of_zero_off_subset
    {α 𝔼 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {μ : Measure α} {D E : Set α} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hSub : D ⊆ E) (F : α → 𝔼) {B : ℝ}
    (hI : IntegrableOn F D μ) (hB : (∫ p in D,‖F p‖ ∂μ) ≤ B)
    (hZero : ∀ p ∈ E,p ∉ D → F p=0) :
    IntegrableOn F E μ ∧ (∫ p in E,‖F p‖ ∂μ) ≤ B := by
  have hEq : D.indicator F=E.indicator F := by
    funext p
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (hSub hp)]
    · rw [Set.indicator_of_notMem hp]
      by_cases he : p ∈ E
      · rw [Set.indicator_of_mem he,hZero p he hp]
      · rw [Set.indicator_of_notMem he]
  have hID : Integrable (D.indicator F) μ := (integrable_indicator_iff hD).mpr hI
  have hIE : IntegrableOn F E μ := (integrable_indicator_iff hE).mp (hEq ▸ hID)
  have hNormEq : D.indicator (fun p => ‖F p‖)=E.indicator (fun p => ‖F p‖) := by
    funext p
    exact (norm_indicator_eq_indicator_norm F p).symm.trans
      ((congrArg norm (congrFun hEq p)).trans (norm_indicator_eq_indicator_norm F p))
  have hIntEq : (∫ p in E,‖F p‖ ∂μ)=(∫ p in D,‖F p‖ ∂μ) := by
    rw [←integral_indicator hE,←integral_indicator hD,hNormEq]
  exact ⟨hIE,hIntEq.trans_le hB⟩

end
end AggarwalHuang
