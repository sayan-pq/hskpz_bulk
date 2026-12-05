module

public import HalfSpaceKPZ.Polymer.ReversibleChainFourthMoment
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Convex.Mul

/-! # Conditional expectation and the discrete fourth-moment estimate -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem integrable_fourth_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun x ↦ f x^4) μ := by
  have h := hf.integrable_norm_pow (by decide : (4:ℕ) ≠ 0)
  exact h.congr (Eventually.of_forall fun x ↦ by
    change ‖f x‖^4 = f x^4
    rw [Real.norm_eq_abs,show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs])

/-- Jensen's inequality contracts the fourth moment under conditioning. -/
theorem integral_fourth_condExp_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    (∫ x, (μ[f|m] x)^4 ∂μ) ≤ ∫ x, f x^4 ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  have hf' : Integrable f μ := hf.integrable (by norm_num)
  have hf₄ := integrable_fourth_of_memLp hf
  have hcv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z^4) := (show Even (4:ℕ) by decide).convexOn_pow
  have h := hcv.map_condExp_le_univ hm (continuous_id.pow 4).lowerSemicontinuous hf' hf₄
  have he : (∫ x, μ[(fun x ↦ f x^4)|m] x ∂μ) = ∫ x, f x^4 ∂μ := integral_condExp hm
  have hNon : 0 ≤ᵐ[μ] (fun x ↦ (μ[f|m] x)^4) := Eventually.of_forall fun x ↦ by positivity
  exact (integral_mono_of_nonneg hNon integrable_condExp h).trans_eq he

/-- A centered martingale difference is cubically orthogonal to a past
measurable martingale value. -/
theorem integral_cubic_mul_eq_zero_of_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {a b : Ω → ℝ} (ha : MemLp a 4 μ) (hb : MemLp b 4 μ) (ma : AEStronglyMeasurable[m] a μ)
    (h₀ : μ[b|m] =ᵐ[μ] 0) :
    (∫ x, a x^3*b x ∂μ) = 0 := by
  let _ : MeasurableSpace Ω := m₀
  have hI : Integrable (a^3*b) μ :=
    integrable_cubic_mul_of_fourth μ ha.aestronglyMeasurable hb.aestronglyMeasurable
      (integrable_fourth_of_memLp ha) (integrable_fourth_of_memLp hb)
  calc
    _ = ∫ x, μ[a^3*b|m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, a x^3 * μ[b|m] x ∂μ :=
      integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left (ma.pow 3) hI
        (hb.integrable (by norm_num)))
    _ = _ := by
      have he : (fun x ↦ a x^3 * μ[b|m] x) =ᵐ[μ] 0 :=
        h₀.mono fun x hx ↦ by
          have hx' : μ[b|m] x = 0 := hx
          change a x^3 * (μ[b|m] x) = 0
          rw [hx',mul_zero]
      rw [integral_congr_ae he]
      exact integral_zero _ _

end HalfSpaceKPZ.Polymer
