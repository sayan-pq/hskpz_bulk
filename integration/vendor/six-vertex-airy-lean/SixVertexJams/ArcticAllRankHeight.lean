import SixVertexJams.ArcticWitnessIntervals

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

theorem arcticRankHasWitnesses_succ (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (m : ℕ)
    (hPrev : ArcticRankHeightTight P u₀ u₁ m) : ArcticRankHasWitnesses P u₀ u₁ (m + 1) := by
  intro T hT ε hε
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨ℓ, hℓ, hWin⟩ := exists_arctic_lowerRank_high_in_interval P hu₀ hU hη m hPrev
  let A := T + 2
  let B := A + ℓ
  have hA : T + 1 < A := by dsimp [A]; linarith
  have hB : A ≤ B := le_add_of_nonneg_right hℓ.le
  obtain ⟨K₁, hK₁, hNeg⟩ := hWin (-B) (-A) (by dsimp [B]; ring)
  obtain ⟨K₂, hK₂, hPos⟩ := hWin A B (by dsimp [B]; ring)
  let K := max K₁ K₂
  refine ⟨A, hA, B, hB, K, hK₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hNeg, hPos] with n hn hp
  intro u hu
  let E₁ (σ : Configuration (n + 1)) := ∀ r ∈ arcticClockRows P n u (-B) (-A),
    arcticEnsemble P σ u (m + 1) (arcticGridTime P n u r) < -K₁
  let E₂ (σ : Configuration (n + 1)) := ∀ r ∈ arcticClockRows P n u A B,
    arcticEnsemble P σ u (m + 1) (arcticGridTime P n u r) < -K₂
  have hContain (σ : Configuration (n + 1)) (h : arcticRankWitnessFailure P u (m + 1) A B K σ) :
      E₁ σ ∨ E₂ σ := h.imp
    (fun h' r hr => (h' r hr).trans_le (neg_le_neg (le_max_left _ _)))
    (fun h' r hr => (h' r hr).trans_le (neg_le_neg (le_max_right _ _)))
  have hUnion := (probabilityOnConfigurations_mono P.weights hContain).trans
    (probabilityOnConfigurations_or_le P.weights E₁ E₂)
  have hE₁ : probabilityOnConfigurations P.weights E₁ < η := hn u hu
  have hE₂ : probabilityOnConfigurations P.weights E₂ < η := hp u hu
  dsimp only [η] at hE₁ hE₂
  linarith only [hUnion, hE₁, hE₂]

/-- Compact height tightness for every rank of the actual arctic
ensemble, the first step of Proposition 6.5. -/
theorem arcticRankHeightTight (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (m : ℕ) : ArcticRankHeightTight P u₀ u₁ m := by
  induction m with
  | zero =>
      intro T hT ε hε
      exact arcticEnsemble_top_compact_height_tight P hu₀ hU hT hε
  | succ m ih =>
      exact arcticRankHeightTight_succ_of_witnesses P hu₀ hU m ih
        (arcticRankHasWitnesses_succ P hu₀ hU m ih)

end

end SixVertexJams.WindowLowerTail
