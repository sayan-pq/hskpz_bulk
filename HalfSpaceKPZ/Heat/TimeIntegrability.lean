module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrability of the endpoint singularities in the heat-kernel estimates -/

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

private theorem integrableOn_Ioo_inv_sqrt_sub (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (√(u - a))⁻¹) (Ioo a b) := by
  have h : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2) : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := (h.comp_sub_right a).1
  rw [zero_add, sub_add_cancel] at h'
  refine (h'.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
  intro u hu
  change (u - a) ^ (-(1 / 2) : ℝ) = (√(u - a))⁻¹
  rw [Real.rpow_neg (sub_nonneg.mpr hu.1.le), Real.sqrt_eq_rpow]

private theorem integrableOn_Ioo_inv_sqrt_sub_right (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (√(b - u))⁻¹) (Ioo a b) := by
  have h : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2) : ℝ)) volume (b - a) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := (h.comp_sub_left b).1
  rw [sub_sub_cancel, sub_zero] at h'
  refine (h'.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
  intro u hu
  change (b - u) ^ (-(1 / 2) : ℝ) = (√(b - u))⁻¹
  rw [Real.rpow_neg (sub_nonneg.mpr hu.2.le), Real.sqrt_eq_rpow]

/-- The product of the inverse square roots of the two time gaps is integrable. -/
theorem integrableOn_Ioo_inv_sqrt_mul_inv_sqrt {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹) (Ioo a b) := by
  let m := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm : IntegrableOn (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹) (Ioo a m) := by
    apply ((integrableOn_Ioo_inv_sqrt_sub a m).const_mul ((√(b - m))⁻¹)).mono'
    · exact (by fun_prop : Measurable (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [mul_comm (√(b - m))⁻¹]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hmb)) (Real.sqrt_le_sqrt (by linarith [hu.2])))
        (by positivity)
  have hn : IntegrableOn (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹) (Ioo m b) := by
    apply ((integrableOn_Ioo_inv_sqrt_sub_right m b).const_mul ((√(m - a))⁻¹)).mono'
    · exact (by fun_prop : Measurable (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr ham)) (Real.sqrt_le_sqrt (by linarith [hu.1])))
        (by positivity)
  have hsingle : IntegrableOn (fun u : ℝ ↦ (√(u - a))⁻¹ * (√(b - u))⁻¹) {m} := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton m)]
    exact integrable_zero_measure
  refine (hm.union (hsingle.union hn)).mono_set ?_
  intro u hu
  rcases lt_trichotomy u m with h | rfl | h
  · exact Or.inl ⟨hu.1, h⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨h, hu.2⟩)

end HalfSpaceKPZ
