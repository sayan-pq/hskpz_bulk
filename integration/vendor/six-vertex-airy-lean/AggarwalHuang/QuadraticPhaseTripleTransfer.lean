import AggarwalHuang.ThreeParameterJacobian
import AggarwalHuang.QuadraticPhasePairTransfer

/-! # Three actual physical Morse coordinates transfer to the positive phase cube -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadraticPhase_triple_image_integrable_norm_le {κ R ρ B : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRρ : R ≤ ρ) (e₁ e₂ e₃ : Bool)
    (F K : ThreeParameterPoint → 𝔼)
    (hK : IntegrableOn K (Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) threeParameterVolume)
    (hB : (∫ p in Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),‖K p‖ ∂threeParameterVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : ThreeParameterPoint =>
      |(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)| •
        F (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) p))
      (threeParameterVolume.restrict
        (morseSignedOpenInterval R e₁ ×ˢ (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃))))
    (hDom : ∀ p ∈ morseSignedOpenInterval R e₁ ×ˢ
        (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃),
      ‖|(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)| •
        F (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) p)‖ ≤ ‖K p‖) :
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2))) threeParameterVolume ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)),‖F p‖ ∂threeParameterVolume) ≤ B := by
  let S := morseSignedOpenInterval R e₁ ×ˢ (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃)
  have hSub (e : Bool) : morseSignedOpenInterval R e ⊆ Icc (-ρ) ρ := by
    intro p hp
    have h := morseSignedOpenInterval_subset_Icc hR.le e hp
    exact ⟨by linarith only [h.1,hRρ],by linarith only [h.2,hRρ]⟩
  have hSubset : S ⊆ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) :=
    Set.prod_mono (hSub e₁) (Set.prod_mono (hSub e₂) (hSub e₃))
  have hIB : (∫ p in S,‖K p‖ ∂threeParameterVolume) ≤ B :=
    (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSubset hmem)).trans hB
  have h := threeParameter_image_integrable_norm_le_of_dom
    (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
    (fun p => κ*p) (fun p => κ*p) (fun p => κ*p)
    (measurableSet_morseSignedOpenInterval R e₁) (measurableSet_morseSignedOpenInterval R e₂)
    (measurableSet_morseSignedOpenInterval R e₃)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (injOn_dysonRadialPhaseParameter_signed hκ e₁) (injOn_dysonRadialPhaseParameter_signed hκ e₂)
    (injOn_dysonRadialPhaseParameter_signed hκ e₃)
    F K (hK.mono_set hSubset) hIB hM hDom
  simpa only [image_dysonRadialPhaseParameter_signed hκ hR] using h

end
end
end AggarwalHuang
