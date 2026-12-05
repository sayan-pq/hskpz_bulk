module

public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Passing the neighboring-increment bracket through a joint weak limit -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- On the event that both neighboring gaps are strictly positive, the
limiting central increment is between the two limiting suffix increments.
The proof only needs joint weak convergence of the five real readouts. -/
theorem ae_neighbor_bracket_of_weakLimit {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ℕ → ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (g₁ g₂ lo mid hi : Ω → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hlo : Continuous lo)
    (hmid : Continuous mid) (hhi : Continuous hi)
    (hApprox : ∀ δ η : ℝ, 0 < δ → 0 < η → ∀ᶠ n in atTop,
      ∀ᵐ p ∂(μs n).toMeasure, δ < g₁ p → δ < g₂ p →
        lo p-η ≤ mid p ∧ mid p ≤ hi p+η) :
    ∀ᵐ p ∂μ.toMeasure, 0 < g₁ p → 0 < g₂ p → lo p ≤ mid p ∧ mid p ≤ hi p := by
  let d (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hPos (j : ℕ) : 0 < d j := by unfold d; positivity
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let U (j : ℕ) := {p | d j < g₁ p ∧ d j < g₂ p ∧
    (mid p < lo p-d j ∨ hi p+d j < mid p)}
  have hOpen (j : ℕ) : IsOpen (U j) :=
    (isOpen_lt continuous_const hg₁).inter ((isOpen_lt continuous_const hg₂).inter
      ((isOpen_lt hmid (hlo.sub continuous_const)).union (isOpen_lt (hhi.add continuous_const) hmid)))
  have hNull (j : ℕ) : μ.toMeasure (U j) = 0 := by
    refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hOpen j)).trans
      (liminf_le_of_frequently_le' ?_)) zero_le
    apply Eventually.frequently
    filter_upwards [hApprox (d j) (d j) (hPos j) (hPos j)] with n hn
    change (μs n).toMeasure (U j) ≤ 0
    apply le_of_eq
    have hn' : ∀ᵐ p ∂(μs n).toMeasure, p ∉ U j := by
      filter_upwards [hn] with p hp hU
      have h := hp hU.1 hU.2.1
      exact hU.2.2.elim (fun hp' ↦ hp'.not_ge h.1) (fun hp' ↦ hp'.not_ge h.2)
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hn'
  have hAll (j : ℕ) : ∀ᵐ p ∂μ.toMeasure, p ∉ U j := by
    apply ae_iff.mpr
    simpa only [not_not,ofPred_mem_eq] using hNull j
  filter_upwards [ae_all_iff.mpr hAll] with p hp hg₁' hg₂'
  constructor
  · by_contra h
    have hDiff : 0 < lo p-mid p := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨j,h₁,h₂,h₃⟩ := ((hd.eventually_lt_const hg₁').and
      ((hd.eventually_lt_const hg₂').and (hd.eventually_lt_const hDiff))).exists
    exact hp j ⟨h₁,h₂,Or.inl (by linarith only [h₃])⟩
  · by_contra h
    have hDiff : 0 < mid p-hi p := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨j,h₁,h₂,h₃⟩ := ((hd.eventually_lt_const hg₁').and
      ((hd.eventually_lt_const hg₂').and (hd.eventually_lt_const hDiff))).exists
    exact hp j ⟨h₁,h₂,Or.inr (by linarith only [h₃])⟩

/-- The log cost of retaining mass `1-exp(-γδ)` tends to zero in the
normalized comparison at a fixed positive increment gap. -/
theorem tendsto_neighbor_bracket_log_cost {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun γ : ℝ ↦ log (1-exp (-γ*δ))/γ) atTop (𝓝 0) := by
  have hD := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ)
  have hE : Tendsto (fun γ : ℝ ↦ exp (-γ*δ)) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp hD
    convert h using 1
    funext γ
    change exp (-γ*δ) = exp (-(δ*γ))
    rw [mul_comm δ,neg_mul]
  have hQ : Tendsto (fun γ : ℝ ↦ 1-exp (-γ*δ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hE
  have hL := (continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp hQ
  simpa only [Function.comp_apply,log_one,div_eq_mul_inv,mul_zero] using hL.mul tendsto_inv_atTop_zero

/-- The exact exponential losses arising in the finite fixed-pin
brackets disappear in the joint weak limit. -/
theorem ae_neighbor_bracket_of_weakLimit_of_log_mass {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ℕ → ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (g₁ g₂ lo mid hi : Ω → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hlo : Continuous lo)
    (hmid : Continuous mid) (hhi : Continuous hi)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop)
    (hApprox : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ p ∂(μs n).toMeasure, δ < g₁ p → δ < g₂ p →
        lo p+log (1-exp (-γ n*δ))/γ n ≤ mid p ∧ mid p ≤ hi p-log (1-exp (-γ n*δ))/γ n) :
    ∀ᵐ p ∂μ.toMeasure, 0 < g₁ p → 0 < g₂ p → lo p ≤ mid p ∧ mid p ≤ hi p := by
  apply ae_neighbor_bracket_of_weakLimit hμ g₁ g₂ lo mid hi hg₁ hg₂ hlo hmid hhi
  intro δ η hδ hη
  have hLim := (tendsto_neighbor_bracket_log_cost hδ).comp hγ
  filter_upwards [hApprox δ hδ,hLim.eventually_const_lt (show -η < 0 by linarith)] with n hn hCost
  change -η < log (1-exp (-γ n*δ))/γ n at hCost
  filter_upwards [hn] with p hp hp₁ hp₂
  exact ⟨by linarith only [(hp hp₁ hp₂).1,hCost],by linarith only [(hp hp₁ hp₂).2,hCost]⟩

end HalfSpaceKPZ.Polymer
