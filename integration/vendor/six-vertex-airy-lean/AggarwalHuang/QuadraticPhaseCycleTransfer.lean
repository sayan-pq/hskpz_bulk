import AggarwalHuang.QuadraticPhasePairTransfer
import AggarwalHuang.FourParameterImageDomination

/-! # The four physical core intervals transfer to the actual positive phase box -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadraticPhase_cycle_image_integrable_norm_le {κ R ρ B : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hRρ : R ≤ ρ) (e₁ e₂ e₃ e₄ : Bool)
    (F K : FourPoleBoxPoint → 𝔼)
    (hK : IntegrableOn K (fourPoleRealBox ρ) fourPoleRealVolume)
    (hB : (∫ p in fourPoleRealBox ρ,‖K p‖ ∂fourPoleRealVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : FourPoleBoxPoint =>
      |(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
        F (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p))
      (fourPoleRealVolume.restrict
        ((morseSignedOpenInterval R e₁ ×ˢ morseSignedOpenInterval R e₂) ×ˢ
          (morseSignedOpenInterval R e₃ ×ˢ morseSignedOpenInterval R e₄))))
    (hDom : ∀ p ∈ (morseSignedOpenInterval R e₁ ×ˢ morseSignedOpenInterval R e₂) ×ˢ
        (morseSignedOpenInterval R e₃ ×ˢ morseSignedOpenInterval R e₄),
      ‖|(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
        F (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤ ‖K p‖) :
    IntegrableOn F ((Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ×ˢ
      (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2))) fourPoleRealVolume ∧
    (∫ p in (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ×ˢ
      (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)),‖F p‖ ∂fourPoleRealVolume) ≤ B := by
  let S := (morseSignedOpenInterval R e₁ ×ˢ morseSignedOpenInterval R e₂) ×ˢ
    (morseSignedOpenInterval R e₃ ×ˢ morseSignedOpenInterval R e₄)
  have hSub (e : Bool) : morseSignedOpenInterval R e ⊆ Icc (-ρ) ρ := by
    intro p hp
    have h := morseSignedOpenInterval_subset_Icc hR.le e hp
    exact ⟨by linarith only [h.1,hRρ],by linarith only [h.2,hRρ]⟩
  have hSubset : S ⊆ fourPoleRealBox ρ :=
    Set.prod_mono (Set.prod_mono (hSub e₁) (hSub e₂)) (Set.prod_mono (hSub e₃) (hSub e₄))
  have hIB : (∫ p in S,‖K p‖ ∂fourPoleRealVolume) ≤ B :=
    (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSubset hmem)).trans hB
  have h := fourParameter_image_integrable_norm_le_of_dom
    (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
    (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
    (fun p => κ*p) (fun p => κ*p) (fun p => κ*p) (fun p => κ*p)
    (measurableSet_morseSignedOpenInterval R e₁) (measurableSet_morseSignedOpenInterval R e₂)
    (measurableSet_morseSignedOpenInterval R e₃) (measurableSet_morseSignedOpenInterval R e₄)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (injOn_dysonRadialPhaseParameter_signed hκ e₁) (injOn_dysonRadialPhaseParameter_signed hκ e₂)
    (injOn_dysonRadialPhaseParameter_signed hκ e₃) (injOn_dysonRadialPhaseParameter_signed hκ e₄)
    F K (hK.mono_set hSubset) hIB hM hDom
  simpa only [image_dysonRadialPhaseParameter_signed hκ hR] using h

end
end
end AggarwalHuang
