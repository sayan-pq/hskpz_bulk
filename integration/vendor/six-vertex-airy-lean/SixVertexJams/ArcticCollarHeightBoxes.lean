import SixVertexJams.ArcticAllRankHeight
import SixVertexJams.ArcticCollarNormalizers
import SixVertexJams.ArcticShapeConcentration

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology BigOperators

noncomputable section

/-- Compact height control for a finite number of ranks simultaneously. -/
theorem exists_arcticHeightBox (P : Parameters) {u₀ u₁ T ε : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) (hε : 0 < ε) (m : ℕ) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        ∃ j : Fin (m + 1), ∃ t : ℝ, |t| ≤ T ∧ M < |arcticEnsemble P σ u j.val t|) < ε := by
  let η := ε / (m + 2 : ℝ)
  have hη : 0 < η := div_pos hε (by positivity)
  have h (j : Fin (m + 1)) := arcticRankHeightTight P hu₀ hU j.val T hT η hη
  choose M hM hMem using h
  let R := 1 + ∑ j, M j
  have hR : 0 < R := by
    dsimp only [R]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hM j).le)
  have hLe (j : Fin (m + 1)) : M j ≤ R :=
    (Finset.single_le_sum (fun k _ => (hM k).le) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_all.mpr hMem] with n hn
  intro u hu
  let E (j : Fin (m + 1)) (σ : Configuration (n + 1)) :=
    ∃ t : ℝ, |t| ≤ T ∧ M j < |arcticEnsemble P σ u j.val t|
  have hCover (σ : Configuration (n + 1))
      (hσ : ∃ j : Fin (m + 1), ∃ t : ℝ, |t| ≤ T ∧ R < |arcticEnsemble P σ u j.val t|) : ∃ j, E j σ := by
    obtain ⟨j, t, ht, h⟩ := hσ
    exact ⟨j, t, ht, (hLe j).trans_lt h⟩
  have hBound := (probabilityOnConfigurations_mono P.weights hCover).trans
    (probabilityOnConfigurations_exists_le P.weights E)
  have hSum : ∑ j, probabilityOnConfigurations P.weights (E j) ≤ ∑ _j : Fin (m + 1), η :=
    Finset.sum_le_sum fun j _ => (hn j u hu).le
  have hηSum : (∑ _j : Fin (m + 1), η) = (m + 1 : ℝ) * η := by simp
  have hεFact : (m + 2 : ℝ) * η = ε := by dsimp only [η]; field_simp
  have hStrict : (m + 1 : ℝ) * η < ε := by linarith only [hεFact, hη]
  rw [hηSum] at hSum
  exact (hBound.trans hSum).trans_lt hStrict

def collarLeftPoint {d : ℕ} (J : CollarCut d) : {t : Fin (d + 1) // ¬J.middleOrder t} :=
  ⟨J.left, fun h => (lt_irrefl J.left) h.1⟩

def collarRightPoint {d : ℕ} (J : CollarCut d) : {t : Fin (d + 1) // ¬J.middleOrder t} :=
  ⟨J.right, fun h => (lt_irrefl J.right) h.2⟩

/-- The two inner endpoint height conditions are measurable from the collars. -/
def arcticCollarInnerBox {n m d : ℕ} (P : Parameters) (B : Resampling.Block (n + 1) m d)
    (J : CollarCut d) (u M : ℝ) (e : J.Observation m (n + 1)) : Prop :=
  let A := arcticBlockIntercept P n u B.firstRow
  let Q := probeVerticalScale P n u
  let v := stepMean P.weights u
  ∀ j : Fin (m + 1), |rescaleColumn A v Q J.left (column 0 (e j (collarLeftPoint J)))| ≤ M ∧
    |rescaleColumn A v Q J.right (column 0 (e j (collarRightPoint J)))| ≤ M

theorem arcticCollarInnerBox_middleData {n m d : ℕ} (P : Parameters)
    (B : Resampling.Block (n + 1) m d) (J : CollarCut d) (u M : ℝ)
    (x : Array m d (n + 1)) (h : arcticCollarInnerBox P B J u M (J.observe x)) :
    let A := arcticBlockIntercept P n u (B.absRow J.left)
    let Q := probeVerticalScale P n u
    let v := stepMean P.weights u
    ∀ j : Fin (m + 1), |(((J.middleData x).start j).val - A) / Q| ≤ M ∧
      |(((J.middleData x).finish j).val - A - v * J.middleLength) / Q| ≤ M := by
  dsimp only
  intro j
  have hj := h j
  unfold rescaleColumn at hj
  simp only [CollarCut.observe, collarLeftPoint, collarRightPoint, RowBridge.column, zero_add, Int.cast_natCast] at hj
  have hL : arcticBlockIntercept P n u (B.absRow J.left) =
      arcticBlockIntercept P n u B.firstRow + stepMean P.weights u * J.left.val := by
    unfold arcticBlockIntercept Resampling.Block.absRow
    push_cast
    ring
  have hR : (J.left.val : ℝ) + (J.middleLength : ℝ) = J.right.val := by
    exact_mod_cast Nat.add_sub_of_le (show J.left.val ≤ J.right.val from J.ordered)
  simp only [CollarCut.middleData]
  rw [hL]
  constructor
  · have he : ((x (j, J.left)).val : ℝ) -
        (arcticBlockIntercept P n u B.firstRow + stepMean P.weights u * J.left.val) =
      ((x (j, J.left)).val : ℝ) - arcticBlockIntercept P n u B.firstRow - stepMean P.weights u * J.left.val := by ring
    rw [he]
    exact hj.1
  · have he : ((x (j, J.right)).val : ℝ) -
        (arcticBlockIntercept P n u B.firstRow + stepMean P.weights u * J.left.val) -
        stepMean P.weights u * J.middleLength =
      ((x (j, J.right)).val : ℝ) - arcticBlockIntercept P n u B.firstRow - stepMean P.weights u * J.right.val := by
      rw [← hR]
      ring
    rw [he]
    exact hj.2

set_option maxHeartbeats 1300000 in
theorem arcticCollar_boxes_of_height_bound {n m d : ℕ} (P : Parameters)
    (B : Resampling.Block (n + 1) m d) (J : CollarCut d) {u : ℝ} (hu : 0 < u)
    (hTop : B.firstRank = 0) (hLower : B.lowerRank < B.firstRow) {T M : ℝ}
    (hTimes : ∀ t : Fin (d + 1), |arcticGridTime P n u (B.absRow t)| ≤ T)
    (σ : Configuration (n + 1))
    (hHeight : ∀ j : Fin (m + 2), ∀ t : ℝ, |t| ≤ T → |arcticEnsemble P σ u j.val t| ≤ M) :
    let X := Configuration.pathCoordinatesEquiv (n + 1) σ
    arcticCollarOuterBox P B u M (B.data X) ∧ arcticCollarInnerBox P B J u M (J.observe (B.extract X)) := by
  dsimp only
  have hl := arcticBlock_extract_grid B P σ hu
  have hw : ∀ t : Fin (d + 1), B.lowerRank < B.absRow t := by
    intro t
    unfold Resampling.Block.absRow
    omega
  have hRank (j : Fin (m + 1)) : B.absRank j = j.val := by simp [Resampling.Block.absRank, hTop]
  have hWall : B.lowerRank = m + 1 := by simp [Resampling.Block.lowerRank, Resampling.Block.lastRank, hTop]
  have hx (j : Fin (m + 1)) (t : Fin (d + 1)) :
      |rescaleColumn (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u) (probeVerticalScale P n u)
        t (column 0 (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ) (j, t)))| ≤ M := by
    rw [← hl j t, hRank]
    exact hHeight ⟨j.val, by have := j.isLt; omega⟩ _ (hTimes t)
  refine ⟨⟨?_, ?_, ?_⟩, fun j => ⟨hx j J.left, hx j J.right⟩⟩
  · intro j
    have h := (abs_le.mp (hx j 0)).1
    simpa only [rescaleColumn, RowBridge.column, zero_add, Int.cast_natCast, Fin.val_zero, Nat.cast_zero,
      mul_zero, sub_zero] using h
  · intro j
    have h := (abs_le.mp (hx j (Fin.last d))).1
    simpa only [rescaleColumn, RowBridge.column, zero_add, Int.cast_natCast, Fin.val_last, sub_add_eq_sub_sub] using h
  · intro t
    rw [← arcticBlock_lower_grid B P σ hu t (hw t), hWall]
    exact (le_abs_self _).trans (hHeight ⟨m + 1, by omega⟩ _ (hTimes t))

end

end SixVertexJams.WindowLowerTail
