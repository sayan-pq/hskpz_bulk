import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rigidity of the vertical shift

The last step of the proof of Theorem 1.3 in Liao and Zhang. This module
takes the two moment identities for the shift as explicit hypotheses.
Obtaining those identities from the Airy probe is a separate problem.
-/

namespace SixVertexJams.Shift

open MeasureTheory

/-- A finite real shift whose exponential moments at 1 and 2 both equal 1
vanishes almost surely. -/
theorem ae_eq_zero_of_exp_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Ω → ℝ)
    (h₁i : Integrable (fun ω => Real.exp (C ω)) μ)
    (h₂i : Integrable (fun ω => Real.exp (2 * C ω)) μ)
    (h₁ : (∫ ω, Real.exp (C ω) ∂μ) = 1)
    (h₂ : (∫ ω, Real.exp (2 * C ω) ∂μ) = 1) :
    C =ᵐ[μ] 0 := by
  let g : Ω → ℝ := fun ω => (Real.exp (C ω) - 1) ^ 2
  have hg : g = fun ω => (Real.exp (2 * C ω) - 2 * Real.exp (C ω)) + 1 := by
    funext ω
    dsimp [g]
    rw [two_mul (C ω), Real.exp_add]
    ring
  have hi : Integrable (fun ω => 2 * Real.exp (C ω)) μ :=
    h₁i.const_mul 2
  have hsub : Integrable (fun ω => Real.exp (2 * C ω) - 2 * Real.exp (C ω)) μ :=
    h₂i.sub hi
  have hc : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hgi : Integrable g μ := by
    rw [hg]
    exact hsub.add hc
  have hg0 : (∫ ω, g ω ∂μ) = 0 := by
    rw [hg, integral_add hsub hc, integral_sub h₂i hi, integral_const_mul, h₁, h₂]
    norm_num [integral_const]
  have hae : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Real.exp (C ω) - 1)) hgi).mp hg0
  filter_upwards [hae] with ω hω
  change g ω = 0 at hω
  change C ω = 0
  have hsquare : (Real.exp (C ω) - 1) * (Real.exp (C ω) - 1) = 0 := by
    simpa [g, pow_two] using hω
  have hval : Real.exp (C ω) - 1 = 0 := (mul_eq_zero.mp hsquare).elim id id
  apply Real.exp_injective
  simpa only [Real.exp_zero] using sub_eq_zero.mp hval

end SixVertexJams.Shift
