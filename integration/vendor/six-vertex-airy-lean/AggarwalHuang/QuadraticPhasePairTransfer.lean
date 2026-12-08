import AggarwalHuang.QuadraticPhaseParameterImage
import AggarwalHuang.TwoParameterJacobian

/-! # Actual local/far pair substitution between physical and phase parameters -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem morseSignedOpenInterval_subset_Icc {R : ℝ} (hR : 0 ≤ R) (e : Bool) :
    morseSignedOpenInterval R e ⊆ Icc (-R) R := by
  intro p hp
  cases e
  · change p ∈ Ioo (-R) 0 at hp
    exact ⟨hp.1.le,by linarith only [hp.2,hR]⟩
  · change p ∈ Ioo 0 R at hp
    exact ⟨by linarith only [hp.1,hR],hp.2.le⟩

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadraticPhase_pair_integrableOn_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (e : Bool) {T : Set ℝ} (hT : MeasurableSet T) (F : ℝ×ℝ → 𝔼) :
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ T) (volume.prod volume) ↔
      IntegrableOn (fun p : ℝ×ℝ => |κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2))
        (morseSignedOpenInterval R e ×ˢ T) (volume.prod volume) := by
  have h := integrableOn_twoParameter_image_iff (dysonRadialPhaseParameter κ) id
    (fun p => κ*p) (fun _ => (1:ℝ)) (measurableSet_morseSignedOpenInterval R e) hT
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_id p)
    (injOn_dysonRadialPhaseParameter_signed hκ e) (fun _ _ _ _ he => he) F
  rw [image_dysonRadialPhaseParameter_signed hκ hR e,Set.image_id] at h
  simpa only [mul_one,twoParameterMap,Prod.map,Prod.map_apply,id_eq] using h

theorem quadraticPhase_pair_integral_eq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (e : Bool) {T : Set ℝ} (hT : MeasurableSet T) (F : ℝ×ℝ → 𝔼) :
    (∫ p in Ioo 0 (κ*R^2/2) ×ˢ T,F p ∂volume.prod volume)=
      ∫ p in morseSignedOpenInterval R e ×ˢ T,|κ*p.1| •
        F (dysonRadialPhaseParameter κ p.1,p.2) ∂volume.prod volume := by
  have h := integral_twoParameter_image_eq (dysonRadialPhaseParameter κ) id
    (fun p => κ*p) (fun _ => (1:ℝ)) (measurableSet_morseSignedOpenInterval R e) hT
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_id p)
    (injOn_dysonRadialPhaseParameter_signed hκ e) (fun _ _ _ _ he => he) F
  rw [image_dysonRadialPhaseParameter_signed hκ hR e,Set.image_id] at h
  simpa only [mul_one,twoParameterMap,Prod.map,Prod.map_apply,id_eq] using h

theorem quadraticPhase_pair_image_integrable_norm_le {κ R B : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (e : Bool) {T : Set ℝ} (hT : MeasurableSet T)
    (F K : ℝ×ℝ → 𝔼) (hK : IntegrableOn K (Icc (-R) R ×ˢ T) (volume.prod volume))
    (hB : (∫ p in Icc (-R) R ×ˢ T,‖K p‖ ∂volume.prod volume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : ℝ×ℝ => |κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2))
      ((volume.prod volume).restrict (morseSignedOpenInterval R e ×ˢ T)))
    (hDom : ∀ p ∈ morseSignedOpenInterval R e ×ˢ T,
      ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖ ≤ ‖K p‖) :
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ T) (volume.prod volume) ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ T,‖F p‖ ∂volume.prod volume) ≤ B := by
  have hSubset : morseSignedOpenInterval R e ×ˢ T ⊆ Icc (-R) R ×ˢ T :=
    Set.prod_mono (morseSignedOpenInterval_subset_Icc hR.le e) (Subset.refl _)
  have hIB : (∫ p in morseSignedOpenInterval R e ×ˢ T,‖K p‖ ∂volume.prod volume) ≤ B :=
    (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSubset hmem)).trans hB
  have h := twoParameter_image_integrable_norm_le_of_dom (dysonRadialPhaseParameter κ) id
    (fun p => κ*p) (fun _ => (1:ℝ)) (measurableSet_morseSignedOpenInterval R e) hT
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_id p)
    (injOn_dysonRadialPhaseParameter_signed hκ e) (fun _ _ _ _ he => he) F K (hK.mono_set hSubset) hIB
    (by simpa only [mul_one,twoParameterMap,Prod.map,Prod.map_apply,id_eq] using hM)
    (by simpa only [mul_one,twoParameterMap,Prod.map,Prod.map_apply,id_eq] using hDom)
  rw [image_dysonRadialPhaseParameter_signed hκ hR e,Set.image_id] at h
  exact h

end
end
end AggarwalHuang
