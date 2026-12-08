import AggarwalHuang.TwoParameterJacobian

/-! # Three independent real contour coordinates and their actual Jacobian -/
namespace AggarwalHuang
open Set MeasureTheory MeasureTheory.Measure
noncomputable section

abbrev ThreeParameterPoint := ℝ × (ℝ × ℝ)

def threeParameterVolume : Measure ThreeParameterPoint :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

local instance : IsAddHaarMeasure threeParameterVolume :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) ((volume : Measure ℝ).prod volume)

def threeParameterMap (Q₁ Q₂ Q₃ : ℝ → ℝ) : ThreeParameterPoint → ThreeParameterPoint :=
  Prod.map Q₁ (Prod.map Q₂ Q₃)

def threeParameterDerivative (a b c : ℝ) : ThreeParameterPoint →L[ℝ] ThreeParameterPoint :=
  ((1:ℝ →L[ℝ] ℝ).smulRight a).prodMap
    (((1:ℝ →L[ℝ] ℝ).smulRight b).prodMap ((1:ℝ →L[ℝ] ℝ).smulRight c))

theorem det_threeParameterDerivative (a b c : ℝ) :
    (threeParameterDerivative a b c).toLinearMap.det=a*b*c := by
  change (((1:ℝ →L[ℝ] ℝ).smulRight a).toLinearMap.prodMap
    (((1:ℝ →L[ℝ] ℝ).smulRight b).toLinearMap.prodMap
      ((1:ℝ →L[ℝ] ℝ).smulRight c).toLinearMap)).det=a*b*c
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap]
  simp [mul_assoc]

theorem image_threeParameterMap (Q₁ Q₂ Q₃ : ℝ → ℝ) (S₁ S₂ S₃ : Set ℝ) :
    threeParameterMap Q₁ Q₂ Q₃ '' (S₁ ×ˢ (S₂ ×ˢ S₃))=
      (Q₁ '' S₁) ×ˢ ((Q₂ '' S₂) ×ˢ (Q₃ '' S₃)) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q.1,hq.1,rfl⟩,⟨q.2.1,hq.2.1,rfl⟩,⟨q.2.2,hq.2.2,rfl⟩⟩
  · rintro ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩,⟨c,hc,hec⟩⟩
    exact ⟨(a,(b,c)),⟨ha,hb,hc⟩,Prod.ext hea (Prod.ext heb hec)⟩

theorem hasFDerivAt_threeParameterMap (Q₁ Q₂ Q₃ : ℝ → ℝ)
    {p : ThreeParameterPoint} {a b c : ℝ}
    (h₁ : HasDerivAt Q₁ a p.1) (h₂ : HasDerivAt Q₂ b p.2.1) (h₃ : HasDerivAt Q₃ c p.2.2) :
    HasFDerivAt (threeParameterMap Q₁ Q₂ Q₃) (threeParameterDerivative a b c) p :=
  HasFDerivAt.prodMap p h₁.hasFDerivAt (HasFDerivAt.prodMap p.2 h₂.hasFDerivAt h₃.hasFDerivAt)

theorem injOn_threeParameterMap (Q₁ Q₂ Q₃ : ℝ → ℝ) {S₁ S₂ S₃ : Set ℝ}
    (h₁ : InjOn Q₁ S₁) (h₂ : InjOn Q₂ S₂) (h₃ : InjOn Q₃ S₃) :
    InjOn (threeParameterMap Q₁ Q₂ Q₃) (S₁ ×ˢ (S₂ ×ˢ S₃)) := by
  intro p hp q hq he
  exact Prod.ext (h₁ hp.1 hq.1 (congrArg (fun v => v.1) he))
    (Prod.ext (h₂ hp.2.1 hq.2.1 (congrArg (fun v => v.2.1) he))
      (h₃ hp.2.2 hq.2.2 (congrArg (fun v => v.2.2) he)))

section
variable (Q₁ Q₂ Q₃ D₁ D₂ D₃ : ℝ → ℝ) {S₁ S₂ S₃ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (hD₁ : ∀ p ∈ S₁,HasDerivAt Q₁ (D₁ p) p) (hD₂ : ∀ p ∈ S₂,HasDerivAt Q₂ (D₂ p) p)
    (hD₃ : ∀ p ∈ S₃,HasDerivAt Q₃ (D₃ p) p)
    (hI₁ : InjOn Q₁ S₁) (hI₂ : InjOn Q₂ S₂) (hI₃ : InjOn Q₃ S₃)
include hS₁ hS₂ hS₃ hD₁ hD₂ hD₃ hI₁ hI₂ hI₃
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem integrableOn_threeParameter_image_iff (F : ThreeParameterPoint → 𝔼) :
    IntegrableOn F ((Q₁ '' S₁) ×ˢ ((Q₂ '' S₂) ×ˢ (Q₃ '' S₃))) threeParameterVolume ↔
      IntegrableOn (fun p => |D₁ p.1*D₂ p.2.1*D₃ p.2.2| • F (threeParameterMap Q₁ Q₂ Q₃ p))
        (S₁ ×ˢ (S₂ ×ˢ S₃)) threeParameterVolume := by
  have hD (p : ThreeParameterPoint) (hp : p ∈ S₁ ×ˢ (S₂ ×ˢ S₃)) :=
    (hasFDerivAt_threeParameterMap Q₁ Q₂ Q₃ (hD₁ _ hp.1) (hD₂ _ hp.2.1)
      (hD₃ _ hp.2.2)).hasFDerivWithinAt (s:=S₁ ×ˢ (S₂ ×ˢ S₃))
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul threeParameterVolume
    (hS₁.prod (hS₂.prod hS₃)) hD (injOn_threeParameterMap Q₁ Q₂ Q₃ hI₁ hI₂ hI₃) F
  rw [image_threeParameterMap] at h
  simpa only [det_threeParameterDerivative] using h

theorem integral_threeParameter_image_eq (F : ThreeParameterPoint → 𝔼) :
    (∫ p in (Q₁ '' S₁) ×ˢ ((Q₂ '' S₂) ×ˢ (Q₃ '' S₃)),F p ∂threeParameterVolume)=
      ∫ p in S₁ ×ˢ (S₂ ×ˢ S₃),|D₁ p.1*D₂ p.2.1*D₃ p.2.2| •
        F (threeParameterMap Q₁ Q₂ Q₃ p) ∂threeParameterVolume := by
  have hD (p : ThreeParameterPoint) (hp : p ∈ S₁ ×ˢ (S₂ ×ˢ S₃)) :=
    (hasFDerivAt_threeParameterMap Q₁ Q₂ Q₃ (hD₁ _ hp.1) (hD₂ _ hp.2.1)
      (hD₃ _ hp.2.2)).hasFDerivWithinAt (s:=S₁ ×ˢ (S₂ ×ˢ S₃))
  have h := integral_image_eq_integral_abs_det_fderiv_smul threeParameterVolume
    (hS₁.prod (hS₂.prod hS₃)) hD (injOn_threeParameterMap Q₁ Q₂ Q₃ hI₁ hI₂ hI₃) F
  rw [image_threeParameterMap] at h
  simpa only [det_threeParameterDerivative] using h

theorem threeParameter_image_integrable_norm_le_of_dom {B : ℝ} (F K : ThreeParameterPoint → 𝔼)
    (hK : IntegrableOn K (S₁ ×ˢ (S₂ ×ˢ S₃)) threeParameterVolume)
    (hB : (∫ p in S₁ ×ˢ (S₂ ×ˢ S₃),‖K p‖ ∂threeParameterVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p => |D₁ p.1*D₂ p.2.1*D₃ p.2.2| • F (threeParameterMap Q₁ Q₂ Q₃ p))
      (threeParameterVolume.restrict (S₁ ×ˢ (S₂ ×ˢ S₃))))
    (hDom : ∀ p ∈ S₁ ×ˢ (S₂ ×ˢ S₃),
      ‖|D₁ p.1*D₂ p.2.1*D₃ p.2.2| • F (threeParameterMap Q₁ Q₂ Q₃ p)‖ ≤ ‖K p‖) :
    IntegrableOn F ((Q₁ '' S₁) ×ˢ ((Q₂ '' S₂) ×ˢ (Q₃ '' S₃))) threeParameterVolume ∧
      (∫ p in (Q₁ '' S₁) ×ˢ ((Q₂ '' S₂) ×ˢ (Q₃ '' S₃)),‖F p‖ ∂threeParameterVolume) ≤ B := by
  have hAE := (ae_restrict_mem (μ:=threeParameterVolume) (hS₁.prod (hS₂.prod hS₃))).mono hDom
  have hI := hK.norm.mono' hM hAE
  have hIB := (integral_mono_ae hI.norm hK.norm hAE).trans hB
  refine ⟨(integrableOn_threeParameter_image_iff Q₁ Q₂ Q₃ D₁ D₂ D₃ hS₁ hS₂ hS₃ hD₁ hD₂ hD₃ hI₁ hI₂ hI₃ F).mpr hI,?_⟩
  rw [integral_threeParameter_image_eq Q₁ Q₂ Q₃ D₁ D₂ D₃ hS₁ hS₂ hS₃ hD₁ hD₂ hD₃ hI₁ hI₂ hI₃ (fun p => ‖F p‖)]
  simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hIB

end
end
end AggarwalHuang
