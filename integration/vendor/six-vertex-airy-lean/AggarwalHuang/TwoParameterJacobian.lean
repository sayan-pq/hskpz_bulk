import AggarwalHuang.FourParameterJacobian

/-! # Two independent real contour coordinates and their actual integral substitution -/
namespace AggarwalHuang
open Set MeasureTheory MeasureTheory.Measure
noncomputable section

def twoParameterMap (Q₁ Q₂ : ℝ → ℝ) : ℝ×ℝ → ℝ×ℝ := Prod.map Q₁ Q₂

def twoParameterDerivative (a b : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  ((1:ℝ →L[ℝ] ℝ).smulRight a).prodMap ((1:ℝ →L[ℝ] ℝ).smulRight b)

theorem det_twoParameterDerivative (a b : ℝ) :
    (twoParameterDerivative a b).toLinearMap.det=a*b := by
  change (((1:ℝ →L[ℝ] ℝ).smulRight a).toLinearMap.prodMap
    ((1:ℝ →L[ℝ] ℝ).smulRight b).toLinearMap).det=a*b
  rw [LinearMap.det_prodMap]
  simp

theorem image_twoParameterMap (Q₁ Q₂ : ℝ → ℝ) (S₁ S₂ : Set ℝ) :
    twoParameterMap Q₁ Q₂ '' (S₁ ×ˢ S₂)=(Q₁ '' S₁) ×ˢ (Q₂ '' S₂) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q.1,hq.1,rfl⟩,⟨q.2,hq.2,rfl⟩⟩
  · rintro ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
    exact ⟨(a,b),⟨ha,hb⟩,Prod.ext hea heb⟩

section
variable (Q₁ Q₂ D₁ D₂ : ℝ → ℝ) {S₁ S₂ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hD₁ : ∀ p ∈ S₁,HasDerivAt Q₁ (D₁ p) p) (hD₂ : ∀ p ∈ S₂,HasDerivAt Q₂ (D₂ p) p)
    (hI₁ : InjOn Q₁ S₁) (hI₂ : InjOn Q₂ S₂)
include hS₁ hS₂ hD₁ hD₂ hI₁ hI₂
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem integrableOn_twoParameter_image_iff (F : ℝ×ℝ → 𝔼) :
    IntegrableOn F ((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) (volume.prod volume) ↔
      IntegrableOn (fun p : ℝ×ℝ => |D₁ p.1*D₂ p.2| • F (twoParameterMap Q₁ Q₂ p))
        (S₁ ×ˢ S₂) (volume.prod volume) := by
  have hD (p : ℝ×ℝ) (hp : p ∈ S₁ ×ˢ S₂) :=
    (HasFDerivAt.prodMap p (hD₁ _ hp.1).hasFDerivAt (hD₂ _ hp.2).hasFDerivAt).hasFDerivWithinAt (s := S₁ ×ˢ S₂)
  have hInj : InjOn (twoParameterMap Q₁ Q₂) (S₁ ×ˢ S₂) := by
    intro p hp q hq he
    exact Prod.ext (hI₁ hp.1 hq.1 (congrArg Prod.fst he)) (hI₂ hp.2 hq.2 (congrArg Prod.snd he))
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    (hS₁.prod hS₂) hD hInj F
  change IntegrableOn F (twoParameterMap Q₁ Q₂ '' _) _ ↔ _ at h
  rw [image_twoParameterMap] at h
  change IntegrableOn F ((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) (volume.prod volume) ↔
    IntegrableOn (fun p : ℝ×ℝ => |(twoParameterDerivative (D₁ p.1) (D₂ p.2)).toLinearMap.det| •
      F (twoParameterMap Q₁ Q₂ p)) (S₁ ×ˢ S₂) (volume.prod volume) at h
  simpa only [det_twoParameterDerivative] using h

theorem integral_twoParameter_image_eq (F : ℝ×ℝ → 𝔼) :
    (∫ p in (Q₁ '' S₁) ×ˢ (Q₂ '' S₂),F p ∂volume.prod volume)=
      ∫ p in S₁ ×ˢ S₂,|D₁ p.1*D₂ p.2| • F (twoParameterMap Q₁ Q₂ p) ∂volume.prod volume := by
  have hD (p : ℝ×ℝ) (hp : p ∈ S₁ ×ˢ S₂) :=
    (HasFDerivAt.prodMap p (hD₁ _ hp.1).hasFDerivAt (hD₂ _ hp.2).hasFDerivAt).hasFDerivWithinAt (s := S₁ ×ˢ S₂)
  have hInj : InjOn (twoParameterMap Q₁ Q₂) (S₁ ×ˢ S₂) := by
    intro p hp q hq he
    exact Prod.ext (hI₁ hp.1 hq.1 (congrArg Prod.fst he)) (hI₂ hp.2 hq.2 (congrArg Prod.snd he))
  have h := integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    (hS₁.prod hS₂) hD hInj F
  change (∫ p in twoParameterMap Q₁ Q₂ '' _,F p ∂_)=_ at h
  rw [image_twoParameterMap] at h
  change (∫ p in (Q₁ '' S₁) ×ˢ (Q₂ '' S₂),F p ∂volume.prod volume)=
    ∫ p in S₁ ×ˢ S₂,|(twoParameterDerivative (D₁ p.1) (D₂ p.2)).toLinearMap.det| •
      F (twoParameterMap Q₁ Q₂ p) ∂volume.prod volume at h
  simpa only [det_twoParameterDerivative] using h

theorem twoParameter_image_integrable_norm_le_of_dom {B : ℝ} (F K : ℝ×ℝ → 𝔼)
    (hK : IntegrableOn K (S₁ ×ˢ S₂) (volume.prod volume))
    (hB : (∫ p in S₁ ×ˢ S₂,‖K p‖ ∂volume.prod volume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : ℝ×ℝ => |D₁ p.1*D₂ p.2| • F (twoParameterMap Q₁ Q₂ p))
      ((volume.prod volume).restrict (S₁ ×ˢ S₂)))
    (hDom : ∀ p ∈ S₁ ×ˢ S₂,‖|D₁ p.1*D₂ p.2| • F (twoParameterMap Q₁ Q₂ p)‖ ≤ ‖K p‖) :
    IntegrableOn F ((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) (volume.prod volume) ∧
      (∫ p in (Q₁ '' S₁) ×ˢ (Q₂ '' S₂),‖F p‖ ∂volume.prod volume) ≤ B := by
  have hDomAE := (ae_restrict_mem (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ))) (hS₁.prod hS₂)).mono hDom
  have hI := hK.norm.mono' hM hDomAE
  have hIB := (integral_mono_ae hI.norm hK.norm hDomAE).trans hB
  refine ⟨(integrableOn_twoParameter_image_iff Q₁ Q₂ D₁ D₂ hS₁ hS₂ hD₁ hD₂ hI₁ hI₂ F).mpr hI,?_⟩
  rw [integral_twoParameter_image_eq Q₁ Q₂ D₁ D₂ hS₁ hS₂ hD₁ hD₂ hI₁ hI₂ (fun p => ‖F p‖)]
  simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hIB

end
end
end AggarwalHuang
