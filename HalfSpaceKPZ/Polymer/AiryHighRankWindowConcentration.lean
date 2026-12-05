module

public import HalfSpaceKPZ.Polymer.AiryHighRankWindowBounds
public import HalfSpaceKPZ.Polymer.AiryHighRankConcentration

/-! # Classical Airy rank rigidity uniformly on growing windows -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- On each fixed band about the classical Airy ranks, the parabolic
ensemble almost surely stays in that band on every sufficiently high
line, uniformly throughout the linear spatial window. -/
theorem ae_parabolicAiryRankedPathLaw_window_classical_band {lo hi : ℝ}
    (hlo : 0 < lo) (hlo' : lo < airyClassicalRankConstant) (hhi' : airyClassicalRankConstant < hi) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
      -hi*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s+s^2 ∧
        f k s+s^2 ≤ -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
  let L := (lo+airyClassicalRankConstant)/2
  let H := (hi+airyClassicalRankConstant)/2
  let δ := min (L-lo) (hi-H)
  have hL : lo < L := by unfold L; linarith
  have hH : H < hi := by unfold H; linarith
  have hδ : 0 < δ := lt_min (sub_pos.mpr hL) (sub_pos.mpr hH)
  have hCL : L < airyClassicalRankConstant := by unfold L; linarith
  have hCH : airyClassicalRankConstant < H := by unfold H; linarith
  obtain ⟨c,hc,hT⟩ := airyRankedProcessLaw_highRank_exponential_bounds_of_classical_band
    (hlo.trans hL) hCL hCH
  have h := ae_airyRankedContinuousPathLaw_window_rank_bounds_of_tails hc hδ (by
    simpa only [neg_mul] using hT)
  have h' : ∀ᵐ f ∂airyRankedContinuousPathLaw,
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        -hi*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s ∧ f k s ≤ -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
    filter_upwards [h] with f hf
    filter_upwards [hf] with k hk
    intro s hs
    obtain ⟨hLo,hHi⟩ := hk s hs
    have hδL : δ ≤ L-lo := min_le_left _ _
    have hδH : δ ≤ hi-H := min_le_right _ _
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hδH]) (by positivity)).trans hLo,
      hHi.trans (mul_le_mul_of_nonneg_right (by linarith only [hδL]) (by positivity))⟩
  rw [parabolicAiryRankedPathLaw_eq_map]
  exact (ae_map_iff measurable_parabolicAiryRankedPathShift.aemeasurable
    (measurableSet_window_rank_bounds lo hi)).mpr (h'.mono fun f hf ↦ by
      simpa only [parabolicAiryRankedPathShift_apply,sub_add_cancel] using hf)

/-- Almost surely, after adding back the parabola, all high lines have the
exact classical rank scale uniformly on `[-rank,rank]`. -/
theorem ae_parabolicAiryRankedPathLaw_window_rank_asymptotic :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        |f k s+s^2+airyClassicalRankConstant*((k+1:ℕ):ℝ)^(2/3:ℝ)| ≤
          ε*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
  let Q := {q : ℚ // 0 < q}
  let C := airyClassicalRankConstant
  let d (q : Q) : ℝ := min (q.val:ℝ) (C/2)
  have hD (q : Q) : 0 < d q := lt_min (by exact_mod_cast q.property)
    (half_pos airyClassicalRankConstant_pos)
  have hBand (q : Q) : ∀ᵐ f ∂parabolicAiryRankedPathLaw,
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        -(C+d q)*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s+s^2 ∧
        f k s+s^2 ≤ -(C-d q)*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
    have h₀ : d q ≤ C/2 := min_le_right _ _
    have hC : 0 < C := airyClassicalRankConstant_pos
    exact ae_parabolicAiryRankedPathLaw_window_classical_band
      (show 0 < C-d q by linarith only [hC,h₀])
      (show C-d q < C by linarith only [hD q])
      (show C < C+d q by linarith only [hD q])
  filter_upwards [ae_all_iff.mpr hBand] with f hf
  intro ε hε
  obtain ⟨q,hq,hqε⟩ := exists_rat_btwn hε
  let q' : Q := ⟨q,by exact_mod_cast hq⟩
  have hδε : d q' ≤ ε := (min_le_left _ _).trans hqε.le
  filter_upwards [hf q'] with k hk
  intro s hs
  obtain ⟨hL,hH⟩ := hk s hs
  let B := ((k+1:ℕ):ℝ)^(2/3:ℝ)
  have hδB : d q'*B ≤ ε*B := mul_le_mul_of_nonneg_right hδε (by unfold B; positivity)
  apply abs_le.mpr
  change -(C+d q')*B ≤ f k s+s^2 at hL
  change f k s+s^2 ≤ -(C-d q')*B at hH
  change -(ε*B) ≤ f k s+s^2+C*B ∧ f k s+s^2+C*B ≤ ε*B
  exact ⟨by linarith only [hL,hδB],by linarith only [hH,hδB]⟩

end HalfSpaceKPZ.Polymer
