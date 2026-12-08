import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Indicator

/-! # Extending a proved integral to a measurable region where the kernel is zero -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_and_integral_norm_eq_of_zero_off_subset
    {α 𝔼 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    (μ : Measure α) {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSub : S ⊆ T) (F : α → 𝔼) (hI : IntegrableOn F S μ)
    (hZero : ∀ p ∈ T,p ∉ S → F p=0) :
    IntegrableOn F T μ ∧ (∫ p in T,‖F p‖ ∂μ)=(∫ p in S,‖F p‖ ∂μ) := by
  have hEq : T.indicator F=S.indicator F := by
    funext p
    by_cases hpS : p ∈ S
    · simp only [indicator_of_mem hpS,indicator_of_mem (hSub hpS)]
    · by_cases hpT : p ∈ T
      · simp only [indicator_of_mem hpT,indicator_of_notMem hpS,hZero p hpT hpS]
      · simp only [indicator_of_notMem hpT,indicator_of_notMem hpS]
  have hTI : IntegrableOn F T μ := (integrable_indicator_iff hT).mp (by
    rw [hEq]
    exact (integrable_indicator_iff hS).mpr hI)
  refine ⟨hTI,?_⟩
  have hNormEq : T.indicator (fun p => ‖F p‖)=S.indicator (fun p => ‖F p‖) := by
    have h := congrArg (fun f : α → 𝔼 => fun p => ‖f p‖) hEq
    simpa only [norm_indicator_eq_indicator_norm] using h
  rw [←integral_indicator hT,←integral_indicator hS,hNormEq]

end
end AggarwalHuang
