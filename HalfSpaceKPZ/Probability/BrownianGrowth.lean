module

public import HalfSpaceKPZ.Probability.BrownianContinuous
public import HalfSpaceKPZ.Probability.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sublinear Brownian growth and negative linear drift -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Brownian paths grow sublinearly almost surely. Time inversion turns the
claim into continuity at zero of a Brownian modification of the inverted process. -/
theorem ae_tendsto_brownian_div_time (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ B t ω / (t : ℝ)) atTop (𝓝 0) := by
  let A (t : ℝ≥0) (ω : Ω) := (t : ℝ) * B (1 / t) ω
  have hA : IsPreBrownianReal A P := hB.toIsPreBrownianReal.inv
  obtain ⟨C, hC, hmod⟩ := exists_brownianReal_modification hA
  let D := Ioi (0 : ℝ≥0)
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense D
  have hcontA : ∀ᵐ ω ∂P, Continuous (fun r : D ↦ A r ω) := by
    filter_upwards [hB.cont] with ω hω
    have hinv : Continuous (fun r : D ↦ 1 / (r : ℝ≥0)) :=
      continuous_const.div continuous_subtypeVal fun r ↦ (show 0 < r.val from r.property).ne'
    exact (NNReal.continuous_coe.comp continuous_subtypeVal).mul (hω.comp hinv)
  have hcontC : ∀ᵐ ω ∂P, Continuous (fun r : D ↦ C r ω) :=
    hC.cont.mono fun _ hω ↦ hω.comp continuous_subtypeVal
  have hle := ae_forall_le_of_dense (μ := P) (X := fun t : D ↦ A t) (Y := fun t : D ↦ C t)
    hQc hQd hcontA hcontC (fun t _ ↦ (hmod t).mono fun _ h ↦ h.le)
  have hge := ae_forall_le_of_dense (μ := P) (X := fun t : D ↦ C t) (Y := fun t : D ↦ A t)
    hQc hQd hcontC hcontA (fun t _ ↦ (hmod t).mono fun _ h ↦ h.ge)
  filter_upwards [hC.tendsto_nhds_zero, hle, hge] with ω h₀ h₁ h₂
  have hinv : Tendsto (fun t : ℝ≥0 ↦ 1 / t) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero
  refine (h₀.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have h := le_antisymm (h₁ ⟨1 / t, div_pos zero_lt_one ht⟩) (h₂ ⟨1 / t, div_pos zero_lt_one ht⟩)
  change A (1 / t) ω = C (1 / t) ω at h
  change C (1 / t) ω = B t ω / (t : ℝ)
  rw [← h]
  change (↑(1 / t) : ℝ) * B (1 / (1 / t)) ω = B t ω / (t : ℝ)
  rw [one_div_div, div_one, NNReal.coe_div, NNReal.coe_one, one_div, div_eq_mul_inv, mul_comm]

/-- Subtracting any positive linear drift sends Brownian paths to minus infinity. -/
theorem ae_tendsto_brownian_sub_drift (hB : IsBrownianReal B P) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ B t ω - b * (t : ℝ)) atTop atBot := by
  filter_upwards [ae_tendsto_brownian_div_time hB] with ω hω
  have hb2 : 0 < b / 2 := by positivity
  have hsmall := hω.eventually (Iio_mem_nhds hb2)
  have hle : ∀ᶠ t : ℝ≥0 in atTop, B t ω - b * (t : ℝ) ≤ -(b / 2) * (t : ℝ) := by
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ≥0)] with t ht htpos
    have h := (div_lt_iff₀ (NNReal.coe_pos.mpr htpos)).mp (show B t ω / (t : ℝ) < b / 2 from ht)
    linarith
  exact tendsto_atBot_mono' atTop hle <|
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (by linarith)

end HalfSpaceKPZ
