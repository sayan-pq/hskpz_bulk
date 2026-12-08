import Mathlib.MeasureTheory.Integral.Prod

/-! # Joint absolute mass vanishes when four native regions cover the moving window -/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem native_product_measure_le_four_regions
    (A W J₁ J₂ J₃ J₄ : Set ℝ) (hCover : W ⊆ J₁ ∪ J₂ ∪ J₃ ∪ J₄) :
    (volume.restrict A).prod (volume.restrict W) ≤
      (volume.restrict A).prod (volume.restrict J₁)+
      (volume.restrict A).prod (volume.restrict J₂)+
      (volume.restrict A).prod (volume.restrict J₃)+
      (volume.restrict A).prod (volume.restrict J₄) := by
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict,
    Measure.prod_restrict,Measure.prod_restrict]
  have hSubset : A ×ˢ W ⊆ (A ×ˢ J₁) ∪ (A ×ˢ J₂) ∪ (A ×ˢ J₃) ∪ (A ×ˢ J₄) := by
    intro p hp
    rcases hCover hp.2 with ((h|h)|h)|h
    · exact Or.inl (Or.inl (Or.inl ⟨hp.1,h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hp.1,h⟩))
    · exact Or.inl (Or.inr ⟨hp.1,h⟩)
    · exact Or.inr ⟨hp.1,h⟩
  refine (Measure.restrict_mono_set (volume.prod volume) hSubset).trans ?_
  refine (Measure.restrict_union_le _ _).trans (add_le_add_left ?_ _)
  refine (Measure.restrict_union_le _ _).trans (add_le_add_left ?_ _)
  exact Measure.restrict_union_le _ _

theorem native_product_four_region_tendsto_zero
    {α : Type*} {l : Filter α} (A W J₁ J₂ J₃ J₄ : α → Set ℝ) (F : α → ℝ × ℝ → ℂ)
    (hCover : ∀ᶠ q in l,W q ⊆ J₁ q ∪ J₂ q ∪ J₃ q ∪ J₄ q)
    (hI₁ : ∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (J₁ q))))
    (hI₂ : ∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (J₂ q))))
    (hI₃ : ∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (J₃ q))))
    (hI₄ : ∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (J₄ q))))
    (hM₁ : Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₁ q))) l (𝓝 0))
    (hM₂ : Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₂ q))) l (𝓝 0))
    (hM₃ : Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₃ q))) l (𝓝 0))
    (hM₄ : Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₄ q))) l (𝓝 0)) :
    (∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (W q)))) ∧
    Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (W q))) l (𝓝 0) ∧
    Tendsto (fun q => ∫ p,F q p ∂(volume.restrict (A q)).prod (volume.restrict (W q))) l (𝓝 0) := by
  let M := fun q => (∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₁ q)))+
    (∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₂ q)))+
    (∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₃ q)))+
    (∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (J₄ q)))
  have hM : Tendsto M l (𝓝 0) := by
    simpa only [M,add_zero] using ((hM₁.add hM₂).add hM₃).add hM₄
  have hData : ∀ᶠ q in l,Integrable (F q) ((volume.restrict (A q)).prod (volume.restrict (W q))) ∧
      (∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (W q))) ≤ M q := by
    filter_upwards [hCover,hI₁,hI₂,hI₃,hI₄] with q hC h₁ h₂ h₃ h₄
    have hDom := native_product_measure_le_four_regions (A q) (W q) (J₁ q) (J₂ q) (J₃ q) (J₄ q) hC
    have h₁₂ := integrable_add_measure.mpr ⟨h₁,h₂⟩
    have h₁₂₃ := integrable_add_measure.mpr ⟨h₁₂,h₃⟩
    have hAll := integrable_add_measure.mpr ⟨h₁₂₃,h₄⟩
    refine ⟨hAll.mono_measure hDom,?_⟩
    have h := integral_mono_measure hDom (ae_of_all _ fun _ => norm_nonneg _) hAll.norm
    rw [integral_add_measure h₁₂₃.norm h₄.norm,integral_add_measure h₁₂.norm h₃.norm,
      integral_add_measure h₁.norm h₂.norm] at h
    exact h
  have hMass : Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (A q)).prod (volume.restrict (W q))) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (hData.mono fun _ h => h.2) hM
  exact ⟨hData.mono fun _ h => h.1,hMass,
    squeeze_zero_norm' (Eventually.of_forall fun q => norm_integral_le_integral_norm (F q)) hMass⟩

end
end AggarwalHuang
