import AggarwalHuang.FourPoleBoxAmbientIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Four independent real contour parameters: the full Jacobian formula -/
namespace AggarwalHuang
open Set MeasureTheory MeasureTheory.Measure
noncomputable section

local instance : IsAddHaarMeasure fourPoleRealVolume :=
  Measure.prod.instIsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))

def fourParameterMap (Q₁ Q₂ Q₃ Q₄ : ℝ → ℝ) : FourPoleBoxPoint → FourPoleBoxPoint :=
  Prod.map (Prod.map Q₁ Q₂) (Prod.map Q₃ Q₄)

def fourParameterDerivative (a b c d : ℝ) : FourPoleBoxPoint →L[ℝ] FourPoleBoxPoint :=
  (((1:ℝ →L[ℝ] ℝ).smulRight a).prodMap ((1:ℝ →L[ℝ] ℝ).smulRight b)).prodMap
    (((1:ℝ →L[ℝ] ℝ).smulRight c).prodMap ((1:ℝ →L[ℝ] ℝ).smulRight d))

theorem det_fourParameterDerivative (a b c d : ℝ) :
    (fourParameterDerivative a b c d).toLinearMap.det=a*b*c*d := by
  let A : ℝ →ₗ[ℝ] ℝ := ((1:ℝ →L[ℝ] ℝ).smulRight a).toLinearMap
  let B : ℝ →ₗ[ℝ] ℝ := ((1:ℝ →L[ℝ] ℝ).smulRight b).toLinearMap
  let C : ℝ →ₗ[ℝ] ℝ := ((1:ℝ →L[ℝ] ℝ).smulRight c).toLinearMap
  let D : ℝ →ₗ[ℝ] ℝ := ((1:ℝ →L[ℝ] ℝ).smulRight d).toLinearMap
  change ((A.prodMap B).prodMap (C.prodMap D)).det=a*b*c*d
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_prodMap]
  simp only [LinearMap.det_ring]
  simp [A,B,C,D,mul_assoc]

theorem hasFDerivAt_fourParameterMap (Q₁ Q₂ Q₃ Q₄ : ℝ → ℝ)
    {p : FourPoleBoxPoint} {a b c d : ℝ}
    (h₁ : HasDerivAt Q₁ a p.1.1) (h₂ : HasDerivAt Q₂ b p.1.2)
    (h₃ : HasDerivAt Q₃ c p.2.1) (h₄ : HasDerivAt Q₄ d p.2.2) :
    HasFDerivAt (fourParameterMap Q₁ Q₂ Q₃ Q₄) (fourParameterDerivative a b c d) p :=
  HasFDerivAt.prodMap p (HasFDerivAt.prodMap p.1 h₁.hasFDerivAt h₂.hasFDerivAt)
    (HasFDerivAt.prodMap p.2 h₃.hasFDerivAt h₄.hasFDerivAt)

theorem injOn_fourParameterMap (Q₁ Q₂ Q₃ Q₄ : ℝ → ℝ) {S₁ S₂ S₃ S₄ : Set ℝ}
    (h₁ : InjOn Q₁ S₁) (h₂ : InjOn Q₂ S₂) (h₃ : InjOn Q₃ S₃) (h₄ : InjOn Q₄ S₄) :
    InjOn (fourParameterMap Q₁ Q₂ Q₃ Q₄) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) := by
  intro p hp q hq he
  exact Prod.ext (Prod.ext (h₁ hp.1.1 hq.1.1 (congrArg (fun v => v.1.1) he))
    (h₂ hp.1.2 hq.1.2 (congrArg (fun v => v.1.2) he)))
    (Prod.ext (h₃ hp.2.1 hq.2.1 (congrArg (fun v => v.2.1) he))
      (h₄ hp.2.2 hq.2.2 (congrArg (fun v => v.2.2) he)))

section
variable (Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄ : ℝ → ℝ) {S₁ S₂ S₃ S₄ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃) (hS₄ : MeasurableSet S₄)
    (hD₁ : ∀ p ∈ S₁,HasDerivAt Q₁ (D₁ p) p) (hD₂ : ∀ p ∈ S₂,HasDerivAt Q₂ (D₂ p) p)
    (hD₃ : ∀ p ∈ S₃,HasDerivAt Q₃ (D₃ p) p) (hD₄ : ∀ p ∈ S₄,HasDerivAt Q₄ (D₄ p) p)
    (hI₁ : InjOn Q₁ S₁) (hI₂ : InjOn Q₂ S₂) (hI₃ : InjOn Q₃ S₃) (hI₄ : InjOn Q₄ S₄)
include hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄



variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem integrableOn_fourParameter_image_iff (F : FourPoleBoxPoint → 𝔼) :
    IntegrableOn F (fourParameterMap Q₁ Q₂ Q₃ Q₄ '' ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))) fourPoleRealVolume ↔
    IntegrableOn (fun p => |D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| •
      F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume := by
  have hD (p : FourPoleBoxPoint) (hp : p ∈ (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) :=
    (hasFDerivAt_fourParameterMap Q₁ Q₂ Q₃ Q₄ (hD₁ _ hp.1.1) (hD₂ _ hp.1.2)
      (hD₃ _ hp.2.1) (hD₄ _ hp.2.2)).hasFDerivWithinAt (s := (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul fourPoleRealVolume
    ((hS₁.prod hS₂).prod (hS₃.prod hS₄)) hD (injOn_fourParameterMap Q₁ Q₂ Q₃ Q₄ hI₁ hI₂ hI₃ hI₄) F
  simpa only [det_fourParameterDerivative] using h

theorem integral_fourParameter_image_eq (F : FourPoleBoxPoint → 𝔼) :
    (∫ p in fourParameterMap Q₁ Q₂ Q₃ Q₄ '' ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)),F p ∂fourPoleRealVolume)=
    ∫ p in (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),|D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| •
      F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p) ∂fourPoleRealVolume := by
  have hD (p : FourPoleBoxPoint) (hp : p ∈ (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) :=
    (hasFDerivAt_fourParameterMap Q₁ Q₂ Q₃ Q₄ (hD₁ _ hp.1.1) (hD₂ _ hp.1.2)
      (hD₃ _ hp.2.1) (hD₄ _ hp.2.2)).hasFDerivWithinAt (s := (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))
  have h := integral_image_eq_integral_abs_det_fderiv_smul fourPoleRealVolume
    ((hS₁.prod hS₂).prod (hS₃.prod hS₄)) hD (injOn_fourParameterMap Q₁ Q₂ Q₃ Q₄ hI₁ hI₂ hI₃ hI₄) F
  simpa only [det_fourParameterDerivative] using h

theorem fourParameter_pullback_integrable_norm_le_of_mapsTo {B : ℝ} {T : Set FourPoleBoxPoint}
    (F : FourPoleBoxPoint → 𝔼)
    (hF : IntegrableOn F T fourPoleRealVolume)
    (hB : (∫ p in T,‖F p‖ ∂fourPoleRealVolume) ≤ B)
    (hQ : MapsTo (fourParameterMap Q₁ Q₂ Q₃ Q₄) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) T) :
    IntegrableOn (fun p => |D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| •
      F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume ∧
    (∫ p in (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),
      ‖|D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| • F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)‖
      ∂fourPoleRealVolume) ≤ B := by
  let S := (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)
  let Q := fourParameterMap Q₁ Q₂ Q₃ Q₄
  have hImage : Q '' S ⊆ T := by
    rintro p ⟨q,hq,rfl⟩
    exact hQ hq
  have hI := (integrableOn_fourParameter_image_iff Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ F).mp (hF.mono_set hImage)
  have hBI : (∫ p in Q '' S,‖F p‖ ∂fourPoleRealVolume) ≤ B :=
    (setIntegral_mono_set hF.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ h => hImage h)).trans hB
  have he := integral_fourParameter_image_eq Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ (fun p => ‖F p‖)
  change (∫ p in Q '' S,‖F p‖ ∂fourPoleRealVolume)=_ at he
  rw [he] at hBI
  refine ⟨hI,?_⟩
  simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hBI

theorem fourParameter_pullback_integrable_norm_le {ρ B : ℝ}
    (F : FourPoleBoxPoint → 𝔼)
    (hF : IntegrableOn F (fourPoleRealBox ρ) fourPoleRealVolume)
    (hB : (∫ p in fourPoleRealBox ρ,‖F p‖ ∂fourPoleRealVolume) ≤ B)
    (hQ₁ : MapsTo Q₁ S₁ (Icc (-ρ) ρ)) (hQ₂ : MapsTo Q₂ S₂ (Icc (-ρ) ρ))
    (hQ₃ : MapsTo Q₃ S₃ (Icc (-ρ) ρ)) (hQ₄ : MapsTo Q₄ S₄ (Icc (-ρ) ρ)) :
    IntegrableOn (fun p => |D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| •
      F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume ∧
    (∫ p in (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),
      ‖|D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| • F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)‖
      ∂fourPoleRealVolume) ≤ B := by
  let S := (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)
  let Q := fourParameterMap Q₁ Q₂ Q₃ Q₄
  have hImage : Q '' S ⊆ fourPoleRealBox ρ := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨⟨hQ₁ hq.1.1,hQ₂ hq.1.2⟩,⟨hQ₃ hq.2.1,hQ₄ hq.2.2⟩⟩
  have hI := (integrableOn_fourParameter_image_iff Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ F).mp (hF.mono_set hImage)
  have hBI : (∫ p in Q '' S,‖F p‖ ∂fourPoleRealVolume) ≤ B :=
    (setIntegral_mono_set hF.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ h => hImage h)).trans hB
  have he := integral_fourParameter_image_eq Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ (fun p => ‖F p‖)
  change (∫ p in Q '' S,‖F p‖ ∂fourPoleRealVolume)=_ at he
  rw [he] at hBI
  refine ⟨hI,?_⟩
  simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hBI

theorem fourParameter_nativeKernel_integrable_norm_le {B : ℝ} {T : Set FourPoleBoxPoint}
    (F K : FourPoleBoxPoint → 𝔼)
    (hF : IntegrableOn F T fourPoleRealVolume)
    (hB : (∫ p in T,‖F p‖ ∂fourPoleRealVolume) ≤ B)
    (hQ : MapsTo (fourParameterMap Q₁ Q₂ Q₃ Q₄) ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) T)
    (hK : AEStronglyMeasurable K (fourPoleRealVolume.restrict ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))))
    (hNorm : ∀ p ∈ (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),‖K p‖=
      |D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| *‖F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)‖) :
    IntegrableOn K ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume ∧
      (∫ p in (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄),‖K p‖ ∂fourPoleRealVolume) ≤ B := by
  obtain ⟨hI,hBI⟩ := fourParameter_pullback_integrable_norm_le_of_mapsTo Q₁ Q₂ Q₃ Q₄ D₁ D₂ D₃ D₄
    hS₁ hS₂ hS₃ hS₄ hD₁ hD₂ hD₃ hD₄ hI₁ hI₂ hI₃ hI₄ F hF hB hQ
  have hEq : (fun p => ‖K p‖)=ᵐ[fourPoleRealVolume.restrict ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))]
      (fun p => ‖|D₁ p.1.1*D₂ p.1.2*D₃ p.2.1*D₄ p.2.2| • F (fourParameterMap Q₁ Q₂ Q₃ Q₄ p)‖) := by
    filter_upwards [ae_restrict_mem ((hS₁.prod hS₂).prod (hS₃.prod hS₄))] with p hp
    simpa only [norm_smul,Real.norm_eq_abs,abs_abs] using hNorm p hp
  have hIK : IntegrableOn K ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)) fourPoleRealVolume :=
    hI.norm.mono' hK (hEq.mono fun p hp => hp.le)
  exact ⟨hIK,(integral_congr_ae hEq).trans_le hBI⟩

end
end
end AggarwalHuang
