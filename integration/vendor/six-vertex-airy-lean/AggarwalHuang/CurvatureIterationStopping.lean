import AggarwalHuang.CurvatureIterationRanks
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The maximal curvature iteration scale
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureIterationLast (δ₀ : ℝ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k}

theorem curvatureIteration_candidates_bddAbove {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) (n : ℕ) :
    BddAbove {k : ℕ | 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k} := by
  refine ⟨⌊Real.sqrt (Real.log (n:ℝ))⌋₊,fun k hk => ?_⟩
  exact Nat.le_floor (curvatureIteration_index_le_sqrt_log hδ hδ' hk)

theorem curvatureIterationLast_width {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) {n : ℕ}
    (hStart : 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0) :
    3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ (curvatureIterationLast δ₀ n) := by
  exact (show ({k : ℕ | 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k}).Nonempty
    from ⟨0,hStart⟩).csSup_mem (curvatureIteration_candidates_bddAbove hδ hδ' n).finite

theorem curvatureIteration_le_last {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) {n k : ℕ}
    (hk : 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k) :
    k ≤ curvatureIterationLast δ₀ n :=
  le_csSup (curvatureIteration_candidates_bddAbove hδ hδ' n) hk

theorem curvatureIteration_width_after_last {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) (n : ℕ) :
    curvatureIterationWidth δ₀ (curvatureIterationLast δ₀ n+1) < 3*curvatureMeshScale n := by
  by_contra h
  have hLe := curvatureIteration_le_last hδ hδ' (le_of_not_gt h)
  exact Nat.not_succ_le_self _ hLe

theorem curvatureIterationLast_le_sqrt_log {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) {n : ℕ}
    (hStart : 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0) :
    (curvatureIterationLast δ₀ n:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) :=
  curvatureIteration_index_le_sqrt_log hδ hδ' (curvatureIterationLast_width hδ hδ' hStart)

theorem eventually_curvatureIterationLast_rank_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 1 →
      3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0 →
      (n:ℝ)^(-(1/25000:ℝ)) ≤
        (curvatureIterationRank n (curvatureIterationLast δ₀ n):ℝ)/(n:ℝ) := by
  filter_upwards [eventually_curvatureIterationRank_paper_lower] with n hn
  intro δ₀ hδ hδ' hStart
  exact hn hδ hδ' _ (curvatureIterationLast_width hδ hδ' hStart)

end

end AggarwalHuang
