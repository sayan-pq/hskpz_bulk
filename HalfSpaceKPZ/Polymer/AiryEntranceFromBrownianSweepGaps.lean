module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepGapCrossing

/-! # Directional Airy entrance growth from a mixed Brownian gap chain -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At each first-sweep gate a strict early transformed gap is enough for
the same directional reduction as a running record. The stochastic input
is the failure probability of this mixed event in the independent drivers. -/
theorem airyEntrance_directional_growth_of_brownianMelon_sweepGapEvidence
    (hμ : Tendsto standardAiryEdgeBrownianMelonLaw atTop
      (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hGaps : ∀ x' ∈ Ioo (0:ℝ) a₀, ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        brownianMelonDriverLaw {w | ¬ ∃ X : ℕ → ℝ, Monotone X ∧
          (2*((k:ℝ)+1)^(2/3:ℝ))*x' ≤ X 0 ∧
          X (k-n) ≤ standardBrownianEdgeTime k (-c*Real.sqrt (((n+1:ℕ):ℝ)/x')) ∧
          brownianMelonSweepGapEvidence k (k-n) ((k:ℝ)+1) X w} ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  refine airyEntrance_directional_growth_of_brownianMelon_coarseCrossing hμ hc ha₀ ?_ hx
  intro x' hx' ε hε
  filter_upwards [hGaps x' hx' ε hε] with n hn
  have hSource := (tendsto_standardAiryEdgeBrownianSource x').eventually_le_atBot 0
  filter_upwards [hn, hSource, eventually_ge_atTop n] with k hk hsy hnk
  let N : ℝ := (k:ℝ)+1
  let τ : ℝ := 2*N^(2/3:ℝ)
  let scale : ℝ := N^(-(1/3):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hscale : 0 < scale := Real.rpow_pos_of_pos hN _
  have hSrc : N+τ*standardAiryEdgeBrownianSource x' k = τ*x' := by
    change N+τ*(x'-N/τ) = τ*x'
    rw [mul_sub, mul_div_cancel₀ _ hτ.ne']
    ring
  have hS : 0 ≤ N+τ*standardAiryEdgeBrownianSource x' k := by
    rw [hSrc]
    exact mul_nonneg hτ.le hx'.1.le
  have hB (F : Fin (k+2) → ℝ) :
      lineEnsembleReverseJumpTimes k F (n+1) = F ⟨k-n,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    congr 1
    exact Fin.ext (by change k+1-(n+1) = k-n; omega)
  refine ⟨hsy, ?_⟩
  simp only [hB]
  apply (measure_brownianMelonRescaledLaw_lateClock_le_noGapChain k (k-n)
    (by omega) N hτ hscale (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ)) hsy hS).trans
  simpa only [hSrc, standardBrownianEdgeTime, mul_zero, add_zero] using hk

end HalfSpaceKPZ.Polymer
