module

public import HalfSpaceKPZ.Polymer.ReversibleChainEighthMoment
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Convex.Mul

/-! # Conditional expectation and eighth moments -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Jensen's inequality contracts the eighth moment under conditioning. -/
theorem integral_eighth_condExp_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : MemLp f 8 μ) :
    (∫ x, (μ[f|m] x)^8 ∂μ) ≤ ∫ x, f x^8 ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  have hf' : Integrable f μ := hf.integrable (by norm_num)
  have hcv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z^8) := (show Even (8:ℕ) by decide).convexOn_pow
  have h := hcv.map_condExp_le_univ hm (continuous_id.pow 8).lowerSemicontinuous hf'
    (integrable_eighth_of_memLp hf)
  have he : (∫ x, μ[(fun x ↦ f x^8)|m] x ∂μ) = ∫ x, f x^8 ∂μ := integral_condExp hm
  have hNon : 0 ≤ᵐ[μ] (fun x ↦ (μ[f|m] x)^8) := Eventually.of_forall fun x ↦ by positivity
  exact (integral_mono_of_nonneg hNon integrable_condExp h).trans_eq he

/-- A centered difference has vanishing integral against the seventh
power of a variable measurable at the conditioning time. -/
theorem integral_seventh_mul_eq_zero_of_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {a b : Ω → ℝ} (ha : MemLp a 8 μ) (hb : MemLp b 8 μ) (ma : AEStronglyMeasurable[m] a μ)
    (h₀ : μ[b|m] =ᵐ[μ] 0) :
    (∫ x, a x^7*b x ∂μ) = 0 := by
  let _ : MeasurableSpace Ω := m₀
  have hI : Integrable (a^7*b) μ := by
    change Integrable (fun x ↦ a x^7*b x) μ
    simpa using integrable_eighth_mixed ha hb 1 (by decide)
  calc
    _ = ∫ x, μ[a^7*b|m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, a x^7 * μ[b|m] x ∂μ :=
      integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left (ma.pow 7) hI
        (hb.integrable (by norm_num)))
    _ = _ := by
      have he : (fun x ↦ a x^7 * μ[b|m] x) =ᵐ[μ] 0 :=
        h₀.mono fun x hx ↦ by
          have hx' : μ[b|m] x = 0 := hx
          change a x^7 * (μ[b|m] x) = 0
          rw [hx',mul_zero]
      rw [integral_congr_ae he]
      exact integral_zero _ _

end HalfSpaceKPZ.Polymer
