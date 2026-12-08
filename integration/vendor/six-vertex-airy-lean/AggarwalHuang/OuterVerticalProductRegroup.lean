import AggarwalHuang.FourPolePairDomination

/-! # Regrouping the outer and vertical coordinates of a fourfold product -/
namespace AggarwalHuang
open MeasureTheory
noncomputable section

section
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

def outerVerticalRegroupEquiv : ((α × β) × (γ × δ)) ≃ᵐ ((β × δ) × (α × γ)) where
  toFun p := ((p.1.2,p.2.2),(p.1.1,p.2.1))
  invFun p := ((p.2.1,p.1.1),(p.2.2,p.1.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (fun p : (α × β) × (γ × δ) => ((p.1.2,p.2.2),(p.1.1,p.2.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (β × δ) × (α × γ) => ((p.2.1,p.1.1),(p.2.2,p.1.2)))
    fun_prop

variable (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]

theorem measurePreserving_outerVerticalRegroupEquiv :
    MeasurePreserving (outerVerticalRegroupEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((ν₁.prod ν₂).prod (μ₁.prod μ₂)) := by
  have h₁ := (Measure.measurePreserving_swap (μ := μ₁) (ν := ν₁)).prod (MeasurePreserving.id (μ₂.prod ν₂))
  have h₂ := measurePreserving_crossedPairEquiv ν₁ μ₁ μ₂ ν₂
  have h₃ := (MeasurePreserving.id (ν₁.prod ν₂)).prod (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁))
  exact h₃.comp (h₂.comp h₁)

theorem integrable_outerVerticalRegroup {V : Type*} [NormedAddCommGroup V]
    {f : ((α × β) × (γ × δ)) → V}
    (hf : Integrable f ((μ₁.prod ν₁).prod (μ₂.prod ν₂))) :
    Integrable (fun p : (β × δ) × (α × γ) => f ((p.2.1,p.1.1),(p.2.2,p.1.2)))
      ((ν₁.prod ν₂).prod (μ₁.prod μ₂)) :=
  ((measurePreserving_outerVerticalRegroupEquiv μ₁ ν₁ μ₂ ν₂).symm outerVerticalRegroupEquiv).integrable_comp_of_integrable hf

theorem integral_outerVerticalRegroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ((α × β) × (γ × δ)) → V) :
    (∫ p,f p ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂)))=
      ∫ p : (β × δ) × (α × γ),f ((p.2.1,p.1.1),(p.2.2,p.1.2)) ∂((ν₁.prod ν₂).prod (μ₁.prod μ₂)) :=
  ((measurePreserving_outerVerticalRegroupEquiv μ₁ ν₁ μ₂ ν₂).symm outerVerticalRegroupEquiv).integral_comp' f |>.symm

end
end
end AggarwalHuang
