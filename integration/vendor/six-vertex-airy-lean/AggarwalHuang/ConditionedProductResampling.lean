import AggarwalHuang.RecenteringNestedMeasure

/-!
# Joint tests of an independently conditioned product
-/

namespace AggarwalHuang

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

theorem measurable_normalizedRestriction_section_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {E : Set (X × Y)} (hE : MeasurableSet E)
    {F : X × Y → ℝ} (hF : Measurable F) :
    Measurable (fun y => ∫ x,F (x,y) ∂normalizedRestriction μ ((fun x => (x,y)) ⁻¹' E)) := by
  simp only [normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  apply (measurable_measure_prodMk_right hE).ennreal_toReal.inv.mul
  have h (y : Y) : (∫ x in (fun x => (x,y)) ⁻¹' E,F (x,y) ∂μ) =
      ∫ x,E.indicator F (x,y) ∂μ := by
    rw [← integral_indicator (measurable_prodMk_right hE)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (((fun x => (x,y)) ⁻¹' E).indicator (fun x => F (x,y))) x = E.indicator F (x,y)
      by_cases hx : (x,y) ∈ E
      · rw [indicator_of_mem (show x ∈ (fun x => (x,y)) ⁻¹' E from hx),indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ (fun x => (x,y)) ⁻¹' E from hx),indicator_of_notMem hx]
  simp_rw [h]
  exact ((hF.indicator hE).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

theorem normalizedRestriction_prod_integral_joint
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (X × Y)} (hE : MeasurableSet E)
    {F : X × Y → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖F x‖ ≤ C) :
    (∫ p, F p ∂normalizedRestriction (μ.prod ν) E) =
      ∫ p, (∫ x, F (x,p.2) ∂normalizedRestriction μ ((fun x => (x,p.2)) ⁻¹' E))
        ∂normalizedRestriction (μ.prod ν) E := by
  classical
  let A (y : Y) : Set X := (fun x => (x,y)) ⁻¹' E
  let G (y : Y) := ∫ x, F (x,y) ∂normalizedRestriction μ (A y)
  have hA (y : Y) : MeasurableSet (A y) := measurable_prodMk_right hE
  have hSection (U : X × Y → ℝ) (y : Y) :
      (∫ x, E.indicator U (x,y) ∂μ) = ∫ x in A y, U (x,y) ∂μ := by
    rw [← integral_indicator (hA y)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change E.indicator U (x,y) = (A y).indicator (fun x => U (x,y)) x
      by_cases h : x ∈ A y
      · rw [indicator_of_mem h,indicator_of_mem (show (x,y) ∈ E from h)]
      · rw [indicator_of_notMem h,indicator_of_notMem (show (x,y) ∉ E from h)])
  have hG : Measurable G := measurable_normalizedRestriction_section_integral μ hE hF
  have hGB (y : Y) : ‖G y‖ ≤ C := by
    let τ := normalizedRestriction μ (A y)
    letI : IsFiniteMeasure τ := ⟨(normalizedRestriction_univ_le_one μ (A y)).trans_lt ENNReal.one_lt_top⟩
    have h := norm_integral_le_of_norm_le_const (μ := τ) (ae_of_all _ fun x => hBound (x,y))
    have hMass : τ.real univ ≤ 1 := by
      rw [measureReal_def,← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (normalizedRestriction_univ_le_one μ (A y))
    exact h.trans (by rw [mul_comm]; exact mul_le_of_le_one_left hC hMass)
  have hFub (U : X × Y → ℝ) (hU : Measurable U) (hUB : ∀ x, ‖U x‖ ≤ C) :
      (∫ x in E,U x ∂μ.prod ν) = ∫ y,(∫ x in A y,U (x,y) ∂μ) ∂ν := by
    rw [← integral_indicator hE]
    have hI : Integrable (E.indicator U) (μ.prod ν) := by
      apply (integrable_const C).mono' (hU.indicator hE).aestronglyMeasurable
      exact ae_of_all _ fun p => by
        by_cases h : p ∈ E
        · simpa only [indicator_of_mem h] using hUB p
        · simp [indicator_of_notMem h,hC]
    rw [integral_prod_symm _ hI]
    exact integral_congr_ae (ae_of_all _ (hSection U))
  change (∫ p,F p ∂normalizedRestriction (μ.prod ν) E) =
    ∫ p,G p.2 ∂normalizedRestriction (μ.prod ν) E
  rw [normalizedRestriction,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [hFub _ hF hBound,hFub (fun p : X × Y => G p.2)
    (hG.comp measurable_snd) (fun p => hGB p.2)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change (∫ x in A y,F (x,y) ∂μ) = ∫ _ in A y,G y ∂μ
  rw [setIntegral_const,smul_eq_mul,show G y = (∫ x,F (x,y) ∂normalizedRestriction μ (A y)) from rfl,
    normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  by_cases h : μ (A y) = 0
  · rw [Measure.restrict_eq_zero.mpr h,integral_zero_measure,measureReal_def,h]
    simp
  · have hPos : μ.real (A y) ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
    change _ = μ.real (A y) * ((μ.real (A y))⁻¹ * _)
    rw [mul_inv_cancel_left₀ hPos]

end

end AggarwalHuang
