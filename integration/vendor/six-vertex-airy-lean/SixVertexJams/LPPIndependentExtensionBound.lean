import Mathlib.MeasureTheory.Measure.Prod

/-! # A block maximum bound from independent continuation -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped ENNReal

/-- A low-probability obstruction in the observed square may be excluded
before selecting an exit to continue. All continuation penalties are then
charged once, using the same fresh measure. -/
theorem measure_good_block_upper_mul_le_of_extension
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (A : Set α)
    {f : ι → α → ℝ} {g : ι → β → ℝ} {H : α × β → ℝ}
    {z C : ℝ} {p : ℝ≥0∞}
    (hA : MeasurableSet {x | x ∈ A ∧ ∃ i, z ≤ f i x}) (hH : Measurable H)
    (hAppend : ∀ i x y, x ∈ A → f i x + g i y ≤ H (x, y))
    (hCont : ∀ i, p ≤ ν {y | -C ≤ g i y}) :
    p * μ {x | x ∈ A ∧ ∃ i, z ≤ f i x} ≤ (μ.prod ν) {w | z - C ≤ H w} := by
  classical
  let E := {x | x ∈ A ∧ ∃ i, z ≤ f i x}
  let D := {w | z - C ≤ H w}
  have hD : MeasurableSet D := measurableSet_le measurable_const hH
  rw [Measure.prod_apply hD]
  rw [← lintegral_indicator_const hA p]
  exact lintegral_mono fun x => by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      obtain ⟨hxA, i, hi⟩ := hx
      refine (hCont i).trans (measure_mono ?_)
      intro y hy
      change z - C ≤ H (x, y)
      change -C ≤ g i y at hy
      linarith only [hi, hy, hAppend i x y hxA]
    · rw [indicator_of_notMem hx]
      exact zero_le _

/-- To bound a block maximum by a fixed target, continue from any
witness of the block event using an independent set of weights. A
uniform lower-tail estimate for the continuation costs only its
reciprocal probability. -/
theorem measure_block_upper_mul_le_of_extension
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : ι → α → ℝ} {g : ι → β → ℝ} {H : α × β → ℝ}
    {z C : ℝ} {p : ℝ≥0∞}
    (hA : MeasurableSet {x | ∃ i, z ≤ f i x}) (hH : Measurable H)
    (hAppend : ∀ i x y, f i x + g i y ≤ H (x, y))
    (hCont : ∀ i, p ≤ ν {y | -C ≤ g i y}) :
    p * μ {x | ∃ i, z ≤ f i x} ≤ (μ.prod ν) {w | z - C ≤ H w} := by
  simpa only [mem_univ, true_and] using measure_good_block_upper_mul_le_of_extension μ ν
    univ (z := z) (by simpa only [mem_univ, true_and] using hA) hH
    (fun i x y _ => hAppend i x y) hCont

end SixVertexJams.GeometricLPP
