import AggarwalHuang.TwoParameterJacobian
import AggarwalHuang.FourPhaseCellAggregation

/-! # Four reflected positive quadrants cover the real product measure -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def signedPositiveParameter (e : Bool) (r : ℝ) : ℝ := (if e then 1 else -1)*r

def signedPositiveQuadrant (e : Bool) : Set ℝ := if e then Ioi 0 else Iio 0

theorem image_signedPositiveParameter_Ioi (e : Bool) :
    signedPositiveParameter e '' Ioi (0:ℝ)=signedPositiveQuadrant e := by
  cases e
  · ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      change 0 < p at hp
      simpa only [signedPositiveQuadrant,signedPositiveParameter,Bool.false_eq_true,↓reduceIte,neg_one_mul,mem_Iio,
        neg_lt_zero] using hp
    · intro hq
      refine ⟨-q,?_,?_⟩
      · change 0 < -q
        exact neg_pos.mpr hq
      · simp [signedPositiveParameter]
  · have h : signedPositiveParameter true = id := by
      funext q
      simp [signedPositiveParameter]
    rw [h, image_id]
    rfl

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem signedPositiveQuadrant_integrableOn_iff (e₁ e₂ : Bool) (F : ℝ×ℝ → 𝔼) :
    IntegrableOn F (signedPositiveQuadrant e₁ ×ˢ signedPositiveQuadrant e₂) (volume.prod volume) ↔
      IntegrableOn (fun p : ℝ×ℝ => F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
        (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
  have hD (e : Bool) (r : ℝ) : HasDerivAt (signedPositiveParameter e) (if e then 1 else -1) r := by
    unfold signedPositiveParameter
    simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul (if e then (1:ℝ) else -1)
  have hInj (e : Bool) : InjOn (signedPositiveParameter e) (Ioi (0:ℝ)) := by
    intro a _ b _ he
    exact mul_left_cancel₀ (by cases e <;> norm_num : (if e then (1:ℝ) else -1) ≠ 0) he
  have h := integrableOn_twoParameter_image_iff (signedPositiveParameter e₁) (signedPositiveParameter e₂)
    (fun _ => if e₁ then 1 else -1) (fun _ => if e₂ then 1 else -1) measurableSet_Ioi measurableSet_Ioi
    (fun r _ => hD e₁ r) (fun r _ => hD e₂ r) (hInj e₁) (hInj e₂) F
  rw [image_signedPositiveParameter_Ioi,image_signedPositiveParameter_Ioi] at h
  have hAbs (e : Bool) : |(if e then (1 : ℝ) else -1)| = 1 := by cases e <;> norm_num
  simp only [abs_mul, hAbs, one_mul, one_smul] at h
  exact h

theorem signedPositiveQuadrant_integral_eq (e₁ e₂ : Bool) (F : ℝ×ℝ → 𝔼) :
    (∫ p in signedPositiveQuadrant e₁ ×ˢ signedPositiveQuadrant e₂,F p ∂volume.prod volume)=
      ∫ p in Ioi 0 ×ˢ Ioi 0,F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) ∂volume.prod volume := by
  have hD (e : Bool) (r : ℝ) : HasDerivAt (signedPositiveParameter e) (if e then 1 else -1) r := by
    unfold signedPositiveParameter
    simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul (if e then (1:ℝ) else -1)
  have hInj (e : Bool) : InjOn (signedPositiveParameter e) (Ioi (0:ℝ)) := by
    intro a _ b _ he
    exact mul_left_cancel₀ (by cases e <;> norm_num : (if e then (1:ℝ) else -1) ≠ 0) he
  have h := integral_twoParameter_image_eq (signedPositiveParameter e₁) (signedPositiveParameter e₂)
    (fun _ => if e₁ then 1 else -1) (fun _ => if e₂ then 1 else -1) measurableSet_Ioi measurableSet_Ioi
    (fun r _ => hD e₁ r) (fun r _ => hD e₂ r) (hInj e₁) (hInj e₂) F
  rw [image_signedPositiveParameter_Ioi,image_signedPositiveParameter_Ioi] at h
  have hAbs (e : Bool) : |(if e then (1 : ℝ) else -1)| = 1 := by cases e <;> norm_num
  simp only [abs_mul, hAbs, one_mul, one_smul] at h
  exact h

theorem four_signed_quadrants_integrable_integral_norm_le (F : ℝ×ℝ → 𝔼) {B : ℝ}
    (hI : ∀ e₁ e₂,IntegrableOn (fun p : ℝ×ℝ => F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume))
    (hB : ∀ e₁ e₂,(∫ p in Ioi 0 ×ˢ Ioi 0,
      ‖F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B) :
    Integrable F (volume.prod volume) ∧ (∫ p,‖F p‖ ∂volume.prod volume) ≤ 4*B := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Iio 0)
  let M := fun e : Bool×Bool => (phaseCellMarginal μ ν e.1).prod (phaseCellMarginal μ ν e.2)
  have hVolume : (volume : Measure ℝ)=μ+ν := by
    have h : (volume : Measure ℝ).restrict (Ioi 0)+volume.restrict (Iic 0)=volume := by
      simpa only [compl_Ioi] using (Measure.restrict_add_restrict_compl (μ := (volume : Measure ℝ)) measurableSet_Ioi)
    rw [←restrict_Iio_eq_restrict_Iic] at h
    exact h.symm
  have hMeasure : (volume : Measure ℝ).prod volume=∑ e : Bool×Bool,M e := by
    rw [hVolume]
    simp only [M,Fintype.sum_prod_type,Fintype.sum_bool,phaseCellMarginal,Bool.false_eq_true,↓reduceIte,
      Measure.prod_add,Measure.add_prod]
    simpa only [add_assoc] using congrArg (fun z : Measure (ℝ×ℝ) => μ.prod μ+z)
      (add_left_comm (ν.prod μ) (μ.prod ν) (ν.prod ν))
  have hCellI (e : Bool×Bool) : Integrable F (M e) := by
    have h := (signedPositiveQuadrant_integrableOn_iff e.1 e.2 F).mpr (hI e.1 e.2)
    rcases e with ⟨e₁,e₂⟩
    cases e₁ <;> cases e₂ <;> simpa only [M,phaseCellMarginal,Bool.false_eq_true,↓reduceIte,μ,ν,signedPositiveQuadrant,
      IntegrableOn,Measure.prod_restrict] using h
  have hCellB (e : Bool×Bool) : (∫ p,‖F p‖ ∂M e) ≤ B := by
    have h := (signedPositiveQuadrant_integral_eq e.1 e.2 (fun p => ‖F p‖)).trans_le (hB e.1 e.2)
    rcases e with ⟨e₁,e₂⟩
    cases e₁ <;> cases e₂ <;> simpa only [M,phaseCellMarginal,Bool.false_eq_true,↓reduceIte,μ,ν,signedPositiveQuadrant,
      Measure.prod_restrict] using h
  rw [hMeasure]
  refine ⟨integrable_finsetSum_measure.mpr (fun e _ => hCellI e),?_⟩
  rw [integral_finsetSum_measure (fun e _ => (hCellI e).norm)]
  exact (Finset.sum_le_sum (fun e _ => hCellB e)).trans_eq (by norm_num)

end
end
end AggarwalHuang
