import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Resampling sections of a conditioned product

Conditioning an independent product on a joint event leaves a
conditional law on the first coordinate obtained by normalizing the
corresponding section of that event.
-/

namespace AggarwalHuang

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def normalizedRestriction {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X) :
    Measure X := (μ A)⁻¹ • μ.restrict A

theorem normalizedRestriction_univ_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) :
    normalizedRestriction μ A univ ≤ 1 := by
  rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  by_cases hA : μ A = 0
  · rw [hA, mul_zero]
    exact zero_le_one
  · rw [ENNReal.inv_mul_cancel hA (measure_ne_top _ _)]

set_option maxHeartbeats 650000 in
theorem normalizedRestriction_prod_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (X × Y)} (hE : MeasurableSet E)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖f x‖ ≤ C) :
    (∫ p, f p.1 ∂(normalizedRestriction (μ.prod ν) E)) =
      ∫ p, (∫ x, f x ∂(normalizedRestriction μ ((fun x => (x, p.2)) ⁻¹' E)))
        ∂(normalizedRestriction (μ.prod ν) E) := by
  classical
  let A (y : Y) : Set X := (fun x => (x,y)) ⁻¹' E
  have hA (y : Y) : MeasurableSet (A y) := measurable_prodMk_right hE
  let g (y : Y) := ∫ x, f x ∂(normalizedRestriction μ (A y))
  have hMeas : Measurable g := by
    simp only [g, normalizedRestriction, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hInt : Measurable fun y => ∫ x in A y, f x ∂μ := by
      have hF := (hf.comp measurable_fst).indicator hE
      have h := (hF.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
      convert h using 1
      ext y
      rw [← integral_indicator (hA y)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (A y).indicator f x = E.indicator (f ∘ Prod.fst) (x, y)
        by_cases hx : x ∈ A y
        · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ E from hx)]
          rfl
        · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, y) ∉ E from hx)]
    exact (measurable_measure_prodMk_right hE).ennreal_toReal.inv.mul hInt
  have hgBound (y : Y) : ‖g y‖ ≤ C := by
    let σ := normalizedRestriction μ (A y)
    letI : IsFiniteMeasure σ :=
      ⟨(normalizedRestriction_univ_le_one μ (A y)).trans_lt ENNReal.one_lt_top⟩
    have h := norm_integral_le_of_norm_le_const (μ := σ) (ae_of_all _ hBound)
    have hm : σ.real univ ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (normalizedRestriction_univ_le_one μ (A y))
    exact h.trans (by rw [mul_comm]; exact mul_le_of_le_one_left hC hm)
  rw [normalizedRestriction, integral_smul_measure, integral_smul_measure]
  congr 1
  change (∫ p in E, f p.1 ∂(μ.prod ν)) = ∫ p in E, g p.2 ∂(μ.prod ν)
  rw [← integral_indicator hE, ← integral_indicator hE]
  have hFub (F : X × Y → ℝ) (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ C) :
      (∫ p, E.indicator F p ∂(μ.prod ν)) =
        ∫ y, (∫ x in A y, F (x, y) ∂μ) ∂ν := by
    have hI : Integrable (E.indicator F) (μ.prod ν) := by
      apply (integrable_const C).mono' (hF.indicator hE).aestronglyMeasurable
      exact ae_of_all _ fun p => by
        by_cases hp : p ∈ E
        · simpa only [indicator_of_mem hp] using hFb p
        · simp [hp, hC]
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change (∫ x, E.indicator F (x, y) ∂μ) = ∫ x in A y, F (x, y) ∂μ
    rw [← integral_indicator (hA y)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change E.indicator F (x, y) = (A y).indicator (fun x => F (x, y)) x
      by_cases hx : x ∈ A y
      · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ E from hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, y) ∉ E from hx)]
  have hf' : Measurable (fun p : X × Y => f p.1) := hf.comp measurable_fst
  have hg' : Measurable (fun p : X × Y => g p.2) := hMeas.comp measurable_snd
  rw [hFub _ hf' (fun p => hBound p.1), hFub _ hg' (fun p => hgBound p.2)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change (∫ x in A y, f x ∂μ) = ∫ _ in A y, g y ∂μ
  rw [setIntegral_const, smul_eq_mul, show g y = (∫ x, f x ∂normalizedRestriction μ (A y)) from rfl,
    normalizedRestriction, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  by_cases hy : μ (A y) = 0
  · rw [Measure.restrict_eq_zero.mpr hy, integral_zero_measure, measureReal_def, hy]
    simp
  · have hp : μ.real (A y) ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
    change _ = μ.real (A y) * ((μ.real (A y))⁻¹ * _)
    rw [mul_inv_cancel_left₀ hp]


/-- A sampled exterior has a section of positive unconditioned mass
almost surely under the conditioned product law. -/
theorem normalizedRestriction_prod_section_pos
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∀ᵐ p ∂(normalizedRestriction (μ.prod ν) E), 0 < μ ((fun x => (x, p.2)) ⁻¹' E) := by
  let A (y : Y) : Set X := (fun x => (x, y)) ⁻¹' E
  let B : Set Y := {y | μ (A y) = 0}
  have hB : MeasurableSet B :=
    (measurable_measure_prodMk_right (μ := μ) hE) (measurableSet_singleton 0)
  have hPre : MeasurableSet (Prod.snd ⁻¹' B : Set (X × Y)) := measurable_snd hB
  rw [ae_iff]
  change normalizedRestriction (μ.prod ν) E {p | ¬ 0 < μ (A p.2)} = 0
  simp only [not_lt, nonpos_iff_eq_zero]
  change normalizedRestriction (μ.prod ν) E (Prod.snd ⁻¹' B) = 0
  rw [normalizedRestriction, Measure.smul_apply, Measure.restrict_apply hPre, smul_eq_mul,
    Measure.prod_apply_symm (hPre.inter hE)]
  have hZ (y : Y) : μ ((fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' B ∩ E)) = 0 := by
    by_cases hy : y ∈ B
    · have hEq : (fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' B ∩ E) = A y := by
        ext x
        change y ∈ B ∧ x ∈ A y ↔ x ∈ A y
        simp [hy]
      rw [hEq]
      exact hy
    · have hEq : (fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' B ∩ E) = ∅ := by
        ext x
        change y ∈ B ∧ x ∈ A y ↔ False
        simp [hy]
      rw [hEq, measure_empty]
  have hInt : (∫⁻ y, μ ((fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' B ∩ E)) ∂ν) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ hZ)
  rw [hInt, mul_zero]

end

end AggarwalHuang
