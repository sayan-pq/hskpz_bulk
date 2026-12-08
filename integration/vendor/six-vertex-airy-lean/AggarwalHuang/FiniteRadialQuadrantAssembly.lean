import AggarwalHuang.RadialProductQuadrantAssembly
import AggarwalHuang.DysonLocalRadialProductTransfer

/-! # Four finite radial arms cover the genuine closed local rectangle -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem image_signedPositiveParameter_Ioo (R : ℝ) (e : Bool) :
    signedPositiveParameter e '' Ioo (0:ℝ) R=morseSignedOpenInterval R e := by
  cases e
  · ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      simp only [signedPositiveParameter,morseSignedOpenInterval,Bool.false_eq_true,↓reduceIte,neg_one_mul]
      change -R < -p ∧ -p < 0
      exact ⟨neg_lt_neg hp.2,neg_neg_of_pos hp.1⟩
    · intro hq
      simp only [morseSignedOpenInterval,Bool.false_eq_true,↓reduceIte] at hq
      refine ⟨-q,⟨neg_pos.mpr hq.2,?_⟩,?_⟩
      · linarith only [hq.1]
      · simp only [signedPositiveParameter,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_neg]
  · have hId : signedPositiveParameter true = id := funext fun r => one_mul r
    rw [hId,Set.image_id]
    rfl

theorem localRectangleMeasure_eq_two_signed_intervals {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℝ).restrict (Icc (-R) R)=
      volume.restrict (morseSignedOpenInterval R false)+volume.restrict (morseSignedOpenInterval R true) := by
  simp only [morseSignedOpenInterval,Bool.false_eq_true,↓reduceIte]
  calc
    _ = (volume : Measure ℝ).restrict (Ioc (-R) R) := restrict_Ioc_eq_restrict_Icc.symm
    _ = volume.restrict (Ioc (-R) 0 ∪ Ioc 0 R) := by rw [Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR) hR]
    _ = volume.restrict (Ioc (-R) 0)+volume.restrict (Ioc 0 R) :=
      Measure.restrict_union (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2) measurableSet_Ioc
    _ = _ := by rw [←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc]

theorem four_finite_signed_quadrants_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {R₁ R₂ B : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (F : ℝ×ℝ → 𝔼)
    (hI : ∀ e₁ e₂ : Bool,IntegrableOn
      (fun p : ℝ×ℝ => F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
      (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume))
    (hB : ∀ e₁ e₂ : Bool,(∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,
      ‖F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B) :
    IntegrableOn F (Icc (-R₁) R₁ ×ˢ Icc (-R₂) R₂) (volume.prod volume) ∧
      (∫ p in Icc (-R₁) R₁ ×ˢ Icc (-R₂) R₂,‖F p‖ ∂volume.prod volume) ≤ 4*B := by
  have hD (e : Bool) (r : ℝ) : HasDerivAt (signedPositiveParameter e) (if e then 1 else -1) r := by
    unfold signedPositiveParameter
    simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul (if e then (1:ℝ) else -1)
  have hInj (e : Bool) (R : ℝ) : InjOn (signedPositiveParameter e) (Ioo 0 R) := by
    intro a _ b _ he
    exact mul_left_cancel₀ (by cases e <;> norm_num : (if e then (1:ℝ) else -1) ≠ 0) he
  have hSI (e₁ e₂ : Bool) : IntegrableOn F
      (morseSignedOpenInterval R₁ e₁ ×ˢ morseSignedOpenInterval R₂ e₂) (volume.prod volume) := by
    have h := integrableOn_twoParameter_image_iff (signedPositiveParameter e₁) (signedPositiveParameter e₂)
      (fun _ => if e₁ then 1 else -1) (fun _ => if e₂ then 1 else -1) measurableSet_Ioo measurableSet_Ioo
      (fun r _ => hD e₁ r) (fun r _ => hD e₂ r) (hInj e₁ R₁) (hInj e₂ R₂) F
    rw [image_signedPositiveParameter_Ioo,image_signedPositiveParameter_Ioo] at h
    apply h.mpr
    have hArm := hI e₁ e₂
    cases e₁ <;> cases e₂ <;> simpa only [Bool.false_eq_true,↓reduceIte,neg_mul,neg_neg,mul_one,one_mul,neg_one_mul,
      abs_one,abs_neg,one_smul,twoParameterMap,Prod.map_def,signedPositiveParameter] using hArm
  have hSB (e₁ e₂ : Bool) : (∫ p in morseSignedOpenInterval R₁ e₁ ×ˢ morseSignedOpenInterval R₂ e₂,
      ‖F p‖ ∂volume.prod volume) ≤ B := by
    have h := integral_twoParameter_image_eq (signedPositiveParameter e₁) (signedPositiveParameter e₂)
      (fun _ => if e₁ then 1 else -1) (fun _ => if e₂ then 1 else -1) measurableSet_Ioo measurableSet_Ioo
      (fun r _ => hD e₁ r) (fun r _ => hD e₂ r) (hInj e₁ R₁) (hInj e₂ R₂) (fun p => ‖F p‖)
    rw [image_signedPositiveParameter_Ioo,image_signedPositiveParameter_Ioo] at h
    rw [h]
    have hArm := hB e₁ e₂
    cases e₁ <;> cases e₂ <;> simpa only [Bool.false_eq_true,↓reduceIte,neg_mul,neg_neg,mul_one,one_mul,neg_one_mul,
      abs_one,abs_neg,one_smul,twoParameterMap,Prod.map_def,signedPositiveParameter] using hArm
  let M := fun e : Bool×Bool =>
    ((volume : Measure ℝ).restrict (morseSignedOpenInterval R₁ e.1)).prod
      ((volume : Measure ℝ).restrict (morseSignedOpenInterval R₂ e.2))
  have hMeasure : ((volume : Measure ℝ).prod volume).restrict (Icc (-R₁) R₁ ×ˢ Icc (-R₂) R₂)=
      ∑ e : Bool×Bool,M e := by
    rw [←Measure.prod_restrict,localRectangleMeasure_eq_two_signed_intervals hR₁,
      localRectangleMeasure_eq_two_signed_intervals hR₂]
    simp only [M,Fintype.sum_prod_type,Fintype.sum_bool,Measure.add_prod,Measure.prod_add]
    abel
  have hMI (e : Bool×Bool) : Integrable F (M e) := by
    simpa only [M,Measure.prod_restrict,IntegrableOn] using hSI e.1 e.2
  have hMB (e : Bool×Bool) : (∫ p,‖F p‖ ∂M e) ≤ B := by
    simpa only [M,Measure.prod_restrict] using hSB e.1 e.2
  constructor
  · change Integrable F _
    rw [hMeasure]
    exact integrable_finsetSum_measure.mpr fun e _ => hMI e
  · rw [hMeasure,integral_finsetSum_measure (fun e _ => (hMI e).norm)]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hMB e)
    simpa using h

end
end AggarwalHuang
