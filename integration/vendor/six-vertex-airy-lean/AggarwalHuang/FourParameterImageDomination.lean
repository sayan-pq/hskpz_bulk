import AggarwalHuang.FourParameterImageProducts

/-! # A physical contour bound gives the native image integral without an integrability premise -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

section
variable (Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄ : ℝ → ℝ) {S₁ S₂ S₃ S₄ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃) (hS₄ : MeasurableSet S₄)
    (hD₁ : ∀ p ∈ S₁,HasDerivAt Q₁ (D₁ p) p) (hD₂ : ∀ p ∈ S₂,HasDerivAt Q₂ (D₂ p) p)
    (hD₃ : ∀ p ∈ S₃,HasDerivAt Q₃ (D₃ p) p) (hD₄ : ∀ p ∈ S₄,HasDerivAt Q₄ (D₄ p) p)
    (hI₁ : InjOn Q₁ S₁) (hI₂ : InjOn Q₂ S₂) (hI₃ : InjOn Q₃ S₃) (hI₄ : InjOn Q₄ S₄)
include hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem fourParameter_image_integrable_norm_le_of_dom {B : ℝ}
    (F K : FourPoleBoxPoint → 𝔼)
    (hK : IntegrableOn K ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume)
    (hB : (∫ p in (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),‖K p‖ ∂fourPoleRealVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : FourPoleBoxPoint =>
      |D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| • F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p))
      (fourPoleRealVolume.restrict ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))))
    (hDom : ∀ p ∈ (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),
      ‖|D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| • F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)‖ ≤ ‖K p‖) :
    IntegrableOn F (((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) ×ˢ ((Q₃ '' S₃) ×ˢ (Q₄ '' S₄))) fourPoleRealVolume ∧
      (∫ p in ((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) ×ˢ ((Q₃ '' S₃) ×ˢ (Q₄ '' S₄)),‖F p‖ ∂fourPoleRealVolume) ≤ B := by
  have hDomAE := (ae_restrict_mem (μ := fourPoleRealVolume) ((hS₁.prod hS₂).prod (hS₃.prod hS₄))).mono hDom
  have hI := hK.norm.mono' hM hDomAE
  have hIB := (integral_mono_ae hI.norm hK.norm hDomAE).trans hB
  have hII := (integrableOn_fourParameter_image_iff Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ F).mpr hI
  rw [image_fourParameterMap] at hII
  refine ⟨hII,?_⟩
  rw [←image_fourParameterMap,integral_fourParameter_image_eq Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ (fun p => ‖F p‖)]
  simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hIB

end
end
end AggarwalHuang
