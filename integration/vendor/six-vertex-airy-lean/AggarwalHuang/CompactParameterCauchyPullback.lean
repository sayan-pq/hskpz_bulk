import AggarwalHuang.TwoParameterJacobian

/-! # Unweighted compact parameter pullbacks with a nonvanishing Jacobian -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem integrable_compact_twoParameter_pullback
    (Q₁ Q₂ D₁ D₂ : ℝ → ℝ) {S₁ S₂ T₁ T₂ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hD₁ : ∀ p ∈ S₁, HasDerivAt Q₁ (D₁ p) p)
    (hD₂ : ∀ p ∈ S₂, HasDerivAt Q₂ (D₂ p) p)
    (hInj₁ : InjOn Q₁ S₁) (hInj₂ : InjOn Q₂ S₂)
    (hMap₁ : MapsTo Q₁ S₁ T₁) (hMap₂ : MapsTo Q₂ S₂ T₂)
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ p ∈ S₁ ×ˢ S₂, c ≤ |D₁ p.1 * D₂ p.2|)
    (F : ℝ × ℝ → ℂ)
    (hF : IntegrableOn F (T₁ ×ˢ T₂) (volume.prod volume))
    (hM : AEStronglyMeasurable (fun p : ℝ × ℝ => F (Q₁ p.1,Q₂ p.2))
      ((volume.prod volume).restrict (S₁ ×ˢ S₂))) :
    IntegrableOn (fun p : ℝ × ℝ => F (Q₁ p.1,Q₂ p.2))
      (S₁ ×ˢ S₂) (volume.prod volume) := by
  have hImage : (Q₁ '' S₁) ×ˢ (Q₂ '' S₂) ⊆ T₁ ×ˢ T₂ := by
    rintro ⟨x,y⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    exact ⟨hMap₁ ha,hMap₂ hb⟩
  have hJ := (integrableOn_twoParameter_image_iff Q₁ Q₂ D₁ D₂ hS₁ hS₂
    hD₁ hD₂ hInj₁ hInj₂ F).mp (hF.mono_set hImage)
  apply (hJ.norm.const_mul c⁻¹).mono' hM
  filter_upwards [ae_restrict_mem (hS₁.prod hS₂)] with p hp
  simp only [norm_smul,Real.norm_eq_abs,abs_abs,twoParameterMap]
  have hN : 0 ≤ ‖F (Q₁ p.1,Q₂ p.2)‖ := norm_nonneg _
  have h := mul_le_mul_of_nonneg_right (hLower p hp) hN
  exact (le_inv_mul_iff₀ hc).mpr h

end
end AggarwalHuang
