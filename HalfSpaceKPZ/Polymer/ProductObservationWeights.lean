module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Basic.ENNReal.BigOperators

/-! # Multiplying each observation measure by a retention weight -/

noncomputable section
public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Multiplying each finite coordinate measure by a bounded nonnegative
weight multiplies the product measure by the product of the weights. -/
theorem pi_withDensity_bounded_observation {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : J → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (w : J → X → ℝ) (mw : ∀ j, Measurable (w j)) (h₀ : ∀ j x, 0 ≤ w j x) (h₁ : ∀ j x, w j x ≤ 1) :
    Measure.pi (fun j ↦ (μ j).withDensity (fun x ↦ ENNReal.ofReal (w j x))) =
      (Measure.pi μ).withDensity (fun x : J → X ↦ ENNReal.ofReal (∏ j, w j (x j))) := by
  apply Measure.pi_eq
  intro s hs
  have hi (j : J) : Integrable (w j) ((μ j).restrict (s j)) :=
    (integrable_const (1:ℝ)).mono' (mw j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h₀ j x)]; exact h₁ j x)
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ (fun j _ ↦ hs j)),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun j _ ↦ h₀ j (x j)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ integral_nonneg (h₀ j))]
  apply prod_congr rfl
  intro j _
  rw [withDensity_apply _ (hs j),← ofReal_integral_eq_lintegral_ofReal (hi j)
    (Filter.Eventually.of_forall (h₀ j))]

end HalfSpaceKPZ.Polymer
