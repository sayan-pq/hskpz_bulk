import SixVertexJams.ArcticRoundedBlocks
import SixVertexJams.BrownianGibbsTestFunctions

/-!
# Exterior evaluations on a finite arctic resampling fiber
-/

namespace SixVertexJams.WindowLowerTail

open Set Spectral Probe LineEnsemble
open scoped Topology

noncomputable section

theorem rankPosition_eq_of_block_exterior {N m d : ℕ} (B : Resampling.Block N m d)
    {σ τ : Configuration N} (h : B.configurationExterior σ = B.configurationExterior τ)
    {j r : ℕ} (hOut : j < B.firstRank ∨ B.lastRank < j ∨ r ≤ B.firstRow ∨ B.endRow ≤ r) :
    rankPosition σ j r = rankPosition τ j r := by
  by_cases hRow : j < r ∧ r ≤ N
  · let p : Resampling.Point N := ⟨⟨r, Nat.lt_succ_of_le hRow.2⟩, ⟨j, hRow.1⟩⟩
    have hp : ¬ B.Inside p := by
      intro hp
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hp
      change B.firstRank ≤ j at h₀
      change j ≤ B.lastRank at h₁
      change B.firstRow < r at h₂
      change r < B.endRow at h₃
      omega
    have hp' := B.column_eq_of_exterior h p hp
    simp only [rankPosition, dif_pos hRow]
    exact congrArg (fun c : Fin N => (c.val : ℤ) + 1) hp'
  · simp only [rankPosition, dif_neg hRow]

theorem arcticEnsemble_eq_of_rounded_exterior {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) {u a b t : ℝ} (hu : 0 < u) (j : ℕ)
    (hL : B.firstRow = firstRowAfter P n u a)
    (hR : B.endRow = lastRowAtOrBefore P n u b)
    (hB : 0 ≤ arcticRowTime P n u b)
    (ht : 0 ≤ arcticRowTime P n u t) (htN : arcticRowTime P n u t < n + 1)
    (hOutside : ¬ (j ∈ Icc B.firstRank B.lastRank ∧ t ∈ Ioo a b))
    {σ τ : Configuration (n + 1)} (h : B.configurationExterior σ = B.configurationExterior τ) :
    arcticEnsemble P σ u j t = arcticEnsemble P τ u j t := by
  let s := arcticRowTime P n u t
  let r := ⌊s⌋₊
  let θ := s - (r : ℝ)
  have hθ : θ ∈ Icc 0 1 := bracket_weight ht
  have he : (r : ℝ) + θ = s := by dsimp [θ]; ring
  have hr : r < n + 1 := by
    exact_mod_cast (Nat.floor_le ht).trans_lt htN
  have hOut : ∀ q : ℕ, r ≤ q → q ≤ r + 1 →
      j < B.firstRank ∨ B.lastRank < j ∨ q ≤ B.firstRow ∨ B.endRow ≤ q := by
    intro q hq hq'
    by_cases hJ : j ∈ Icc B.firstRank B.lastRank
    · have hT : t ≤ a ∨ b ≤ t := by
        have hBad : ¬ t ∈ Ioo a b := fun ht' => hOutside ⟨hJ, ht'⟩
        simpa only [mem_Ioo, not_and_or, not_lt] using hBad
      have hH := (probeTimeScale_pos P n hu).le
      rcases hT with hT | hT
      · right; right; left
        apply hq'.trans
        rw [hL, firstRowAfter]
        exact Nat.succ_le_succ (Nat.floor_mono (by
          unfold s arcticRowTime
          gcongr))
      · right; right; right
        apply le_trans _ hq
        rw [hR, lastRowAtOrBefore]
        exact Nat.floor_mono (by
          unfold s arcticRowTime
          gcongr)
    · simp only [mem_Icc, not_and_or, not_le] at hJ
      exact hJ.imp_right Or.inl
  have h₀ := rankPosition_eq_of_block_exterior B h (hOut r le_rfl (Nat.le_succ _))
  have h₁ := rankPosition_eq_of_block_exterior B h (hOut (r + 1) (Nat.le_succ _) le_rfl)
  have hEq : rankInterpolation σ j s = rankInterpolation τ j s := by
    rw [← he, rankInterpolation_between σ j r hθ hr, rankInterpolation_between τ j r hθ hr, h₀, h₁]
  change (rankInterpolation σ j s - _ - _) / probeVerticalScale P n u =
    (rankInterpolation τ j s - _ - _) / probeVerticalScale P n u
  rw [hEq]

theorem exteriorEvaluations_eq_of_rounded_exterior {n m d k : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) {u a b : ℝ} (hu : 0 < u)
    (I : Finset (ExteriorIndex k m a b))
    (hK : B.firstRank = k) (hL : B.firstRow = firstRowAfter P n u a)
    (hR : B.endRow = lastRowAtOrBefore P n u b)
    (hB : 0 ≤ arcticRowTime P n u b)
    (hT : ∀ i : I, 0 ≤ arcticRowTime P n u i.val.val.2 ∧ arcticRowTime P n u i.val.val.2 < n + 1)
    {σ τ : Configuration (n + 1)} (h : B.configurationExterior σ = B.configurationExterior τ) :
    exteriorEvaluations I (arcticEnsemble P σ u) = exteriorEvaluations I (arcticEnsemble P τ u) := by
  funext i
  apply arcticEnsemble_eq_of_rounded_exterior B P hu _ hL hR hB (hT i).1 (hT i).2 _ h
  simpa only [Resampling.Block.lastRank, hK] using i.val.prop

end

end SixVertexJams.WindowLowerTail
