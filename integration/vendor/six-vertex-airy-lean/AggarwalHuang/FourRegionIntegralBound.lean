import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Four genuine regional L1 bounds control their union -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_four_union_integral_norm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → ℂ) {A B C D : Set α} {LA LB LC LD : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hIA : IntegrableOn F A μ) (hIB : IntegrableOn F B μ) (hIC : IntegrableOn F C μ) (hID : IntegrableOn F D μ)
    (hBA : (∫ p in A,‖F p‖ ∂μ) ≤ LA) (hBB : (∫ p in B,‖F p‖ ∂μ) ≤ LB)
    (hBC : (∫ p in C,‖F p‖ ∂μ) ≤ LC) (hBD : (∫ p in D,‖F p‖ ∂μ) ≤ LD) :
    IntegrableOn F (A ∪ B ∪ C ∪ D) μ ∧
      (∫ p in A ∪ B ∪ C ∪ D,‖F p‖ ∂μ) ≤ LA+LB+LC+LD := by
  have hU := ((hIA.union hIB).union hIC).union hID
  have hUA : Integrable (A.indicator (fun p => ‖F p‖)) μ := (integrable_indicator_iff hA).mpr hIA.norm
  have hUB : Integrable (B.indicator (fun p => ‖F p‖)) μ := (integrable_indicator_iff hB).mpr hIB.norm
  have hUC : Integrable (C.indicator (fun p => ‖F p‖)) μ := (integrable_indicator_iff hC).mpr hIC.norm
  have hUD : Integrable (D.indicator (fun p => ‖F p‖)) μ := (integrable_indicator_iff hD).mpr hID.norm
  have hUI : Integrable ((A ∪ B ∪ C ∪ D).indicator (fun p => ‖F p‖)) μ :=
    (integrable_indicator_iff (((hA.union hB).union hC).union hD)).mpr hU.norm
  have hPoint (p : α) : (A ∪ B ∪ C ∪ D).indicator (fun q => ‖F q‖) p ≤
      A.indicator (fun q => ‖F q‖) p+B.indicator (fun q => ‖F q‖) p+
        C.indicator (fun q => ‖F q‖) p+D.indicator (fun q => ‖F q‖) p := by
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> by_cases hc : p ∈ C <;> by_cases hd : p ∈ D
    all_goals simp only [indicator,mem_union,ha,hb,hc,hd,or_true,or_false,↓reduceIte]
    all_goals nlinarith only [norm_nonneg (F p)]
  have h := integral_mono hUI (((hUA.add hUB).add hUC).add hUD) hPoint
  have h12 := integral_add hUA hUB
  have h123 := integral_add (hUA.add hUB) hUC
  have h1234 := integral_add ((hUA.add hUB).add hUC) hUD
  simp only [Pi.add_apply] at h12 h123 h1234
  simp only [Pi.add_apply] at h
  rw [h1234,h123,h12,
    integral_indicator (((hA.union hB).union hC).union hD),integral_indicator hA,integral_indicator hB,
    integral_indicator hC,integral_indicator hD] at h
  exact ⟨hU,by linarith only [h,hBA,hBB,hBC,hBD]⟩

end
end AggarwalHuang
