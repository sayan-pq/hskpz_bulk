import SixVertexJams.ArcticRankCompactHeight
import SixVertexJams.RowBridgeInteractionLimit

namespace SixVertexJams.WindowLowerTail

open Set Spectral Probe Brownian LineEnsemble RowBridge

noncomputable section

/-- The column intercept in the frame of a resampling block whose local
row coordinates start at zero. The lattice path coordinates are zero-based. -/
def arcticBlockIntercept (P : Parameters) (n : ℕ) (u : ℝ) (r : ℕ) : ℝ :=
  arcticReferenceIntercept P n u 0 + stepMean P.weights u * r - 1

theorem arcticRankHeight_at_column (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    {u : ℝ} (hu : 0 < u) (j l : ℕ) {s : ℕ} {b : ℤ} (hr : l + s ≤ n + 1)
    (hb : rankPosition σ j (l + s) = b + 1) :
    arcticEnsemble P σ u j (arcticGridTime P n u (l + s)) =
      ((b : ℝ) - arcticBlockIntercept P n u l - stepMean P.weights u * s) /
        probeVerticalScale P n u := by
  unfold arcticGridTime
  rw [arcticEnsemble_grid P σ j hu hr, hb]
  unfold arcticBlockIntercept arcticReferenceIntercept
  push_cast
  congr 1
  ring

theorem arcticBlock_extract_grid {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u)
    (j : Fin (m + 1)) (t : Fin (d + 1)) :
    arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u (B.absRow t)) =
      RowBridge.rescaleColumn (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
        (probeVerticalScale P n u) t (RowBridge.column 0 (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ) (j, t))) :=
  arcticRankHeight_at_column P σ hu _ _ (B.absRow_le t) (rankPosition_eq_block_extract B σ j t)

theorem arcticBlock_lower_grid {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u)
    (t : Fin (d + 1)) (h : B.lowerRank < B.absRow t) :
    arcticEnsemble P σ u B.lowerRank (arcticGridTime P n u (B.absRow t)) =
      RowBridge.rescaleColumn (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
        (probeVerticalScale P n u) t ((B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)).lower.height t) :=
  arcticRankHeight_at_column P σ hu _ _ (B.absRow_le t) (rankPosition_eq_block_lower_wall B σ t h)

theorem arcticBlock_upper_grid {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u)
    (t : Fin (d + 1)) (h : 0 < B.firstRank) :
    arcticEnsemble P σ u (B.firstRank - 1) (arcticGridTime P n u (B.absRow t)) =
      RowBridge.rescaleColumn (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
        (probeVerticalScale P n u) t ((B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)).upper.height t) := by
  have hRank : B.firstRank - 1 < B.absRow t := by
    have hp := B.absRank_lt_absRow 0 t
    change B.firstRank + (0 : Fin (m + 1)).val < B.absRow t at hp
    simpa using lt_of_le_of_lt (Nat.sub_le B.firstRank 1) hp
  apply arcticRankHeight_at_column P σ hu _ _ (B.absRow_le t)
  change rankPosition σ (B.firstRank - 1) (B.absRow t) =
    (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)).upper.height t + 1
  rw [rankPosition, dif_pos ⟨hRank, B.absRow_le t⟩]
  simp only [Resampling.Block.data, Resampling.Block.upperColumn, dif_pos h]

theorem arcticBlockGridTime_linear (P : Parameters) {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    {u : ℝ} (hu : 0 < u) (hd : 0 < d) (t : Fin (d + 1)) :
    arcticGridTime P n u (B.absRow t) =
      physicalTime (arcticGridTime P n u B.firstRow) (arcticGridTime P n u B.endRow) (RowBridge.bridgeGrid d t) := by
  have hH := (probeTimeScale_pos P n hu).ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold arcticGridTime probeGridTime Resampling.Block.absRow Resampling.Block.endRow
  rw [physicalTime_apply]
  change (((B.firstRow + t.val : ℕ) : ℝ) - _) / probeTimeScale P n u = _ + (_ - _) * ((t.val : ℝ) / d)
  push_cast
  field_simp
  ring

theorem arcticBlockGridTime_duration (P : Parameters) {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (u : ℝ) :
    arcticGridTime P n u B.endRow - arcticGridTime P n u B.firstRow = (d : ℝ) / probeTimeScale P n u := by
  unfold arcticGridTime probeGridTime Resampling.Block.endRow
  rw [← sub_div, Nat.cast_add]
  congr 1
  ring

theorem arcticEnsemble_affine_on_cells {n : ℕ} (P : Parameters) (σ : Configuration (n + 1))
    {u : ℝ} (hu : 0 < u) (j r : ℕ) (hr : r < n + 1) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    arcticEnsemble P σ u j ((1 - θ) * arcticGridTime P n u r + θ * arcticGridTime P n u (r + 1)) =
      (1 - θ) * arcticEnsemble P σ u j (arcticGridTime P n u r) +
        θ * arcticEnsemble P σ u j (arcticGridTime P n u (r + 1)) := by
  let s := arcticGridTime P n u r
  let t := arcticGridTime P n u (r + 1)
  let H := probeTimeScale P n u
  let c := probeRowCenter P n u
  let N := (n + 1 : ℝ)
  let v := stepMean P.weights u
  let Q := probeVerticalScale P n u
  have hs : c + H * s = r := arcticRowTime_grid P n hu r
  have ht : c + H * t = ((r + 1 : ℕ) : ℝ) := arcticRowTime_grid P n hu (r + 1)
  have hMid : c + H * ((1 - θ) * s + θ * t) = (r : ℝ) + θ := by
    have he : c + H * ((1 - θ) * s + θ * t) = (1 - θ) * (c + H * s) + θ * (c + H * t) := by ring
    rw [he, hs, ht, Nat.cast_add, Nat.cast_one]
    ring
  change (rankInterpolation σ j (c + H * ((1 - θ) * s + θ * t)) - N * curveAbscissaAtTilt P u -
    v * H * ((1 - θ) * s + θ * t)) / Q =
    (1 - θ) * ((rankInterpolation σ j (c + H * s) - N * curveAbscissaAtTilt P u - v * H * s) / Q) +
      θ * ((rankInterpolation σ j (c + H * t) - N * curveAbscissaAtTilt P u - v * H * t) / Q)
  rw [hMid, hs, ht, rankInterpolation_between σ j r hθ hr, rankInterpolation_row σ j hr.le,
    rankInterpolation_row σ j (Nat.succ_le_of_lt hr)]
  ring

theorem rescaledColumnPath_affine_on_cells {d : ℕ} (hd : 0 < d) (a v R : ℝ)
    (x : Fin (d + 1) → ℤ) (s : UnitTime) (i : Fin d)
    (h₀ : (i.val : ℝ) ≤ (d : ℝ) * (s : ℝ))
    (h₁ : (d : ℝ) * (s : ℝ) ≤ (i.val : ℝ) + 1) :
    let θ := (d : ℝ) * (s : ℝ) - i.val
    rescaledColumnPath a v R x s =
      (1 - θ) * rescaledColumnPath a v R x (RowBridge.bridgeGrid d i.castSucc) +
        θ * rescaledColumnPath a v R x (RowBridge.bridgeGrid d i.succ) := by
  let z (j : Fin d) := (x j.succ : ℝ) - (x j.castSucc : ℝ) - v
  let A := (((x 0 : ℝ) - a) / R)
  let θ := (d : ℝ) * (s : ℝ) - i.val
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm (t : Fin (d + 1)) : (d : ℝ) * (RowBridge.bridgeGrid d t : ℝ) = t.val :=
    mul_div_cancel₀ _ hd'
  have hGrid (t : Fin (d + 1)) : walkInterpolation z (RowBridge.bridgeGrid d t) = realPrefix z t.val := by
    rw [← rawWalkInterpolation_eq_walkInterpolation, hm, rawWalkInterpolation_nat]
  change A + R⁻¹ * walkInterpolation z s =
    (1 - θ) * (A + R⁻¹ * walkInterpolation z (RowBridge.bridgeGrid d i.castSucc)) +
      θ * (A + R⁻¹ * walkInterpolation z (RowBridge.bridgeGrid d i.succ))
  rw [hGrid, hGrid, walkInterpolation_apply_cell_convex z s i h₀ h₁]
  simp only [Fin.coe_castSucc, Fin.val_succ]
  change A + _ * ((1 - θ) * realPrefix z i.val + θ * realPrefix z (i.val + 1)) = _
  ring

set_option maxHeartbeats 1200000 in
/-- The rescaled lattice block interpolation is exactly the corresponding
physical-time restriction of the continuous configuration ensemble. -/
theorem arcticRescaledArray_eq_extractBlock {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) (hd : 0 < d) :
    RowBridge.rescaledArray 0 (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
      (probeVerticalScale P n u) (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)) =
      extractBlock (arcticGridTime P n u B.firstRow) (arcticGridTime P n u B.endRow) B.firstRank m
        (arcticEnsemble P σ u) := by
  funext j
  ext s
  obtain ⟨i, h₀, h₁⟩ := exists_walkInterpolation_cell hd s
  let A := B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)
  let X := RowBridge.rescaledArray 0 (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
    (probeVerticalScale P n u) A
  let θ := (d : ℝ) * (s : ℝ) - i.val
  have hθ : θ ∈ Icc 0 1 := ⟨sub_nonneg.mpr h₀, by dsimp [θ]; linarith only [h₁]⟩
  let tL := arcticGridTime P n u B.firstRow
  let tR := arcticGridTime P n u B.endRow
  let J := B.absRank j
  let r := B.absRow i.castSucc
  have hr : r < n + 1 := by
    have he := B.lastRow_le
    have hi := i.isLt
    change B.firstRow + i.val < n + 1
    omega
  have he : B.absRow i.succ = r + 1 := by
    change B.firstRow + (i.val + 1) = B.firstRow + i.val + 1
    omega
  have hGrid (t' : Fin (d + 1)) : X j (RowBridge.bridgeGrid d t') =
      arcticEnsemble P σ u J (arcticGridTime P n u (B.absRow t')) := by
    rw [RowBridge.rescaledArray_grid hd]
    exact (arcticBlock_extract_grid B P σ hu j t').symm
  have hAffine : physicalTime tL tR s =
      (1 - θ) * arcticGridTime P n u r + θ * arcticGridTime P n u (r + 1) := by
    rw [← he, arcticBlockGridTime_linear P B hu hd i.castSucc,
      arcticBlockGridTime_linear P B hu hd i.succ]
    simp only [tL, tR, physicalTime_apply, RowBridge.bridgeGrid, Fin.coe_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, θ]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  change X j s = arcticEnsemble P σ u J (physicalTime tL tR s)
  rw [hAffine, arcticEnsemble_affine_on_cells P σ hu J r hr hθ, ← he, ← hGrid i.succ, ← hGrid i.castSucc]
  exact rescaledColumnPath_affine_on_cells hd _ _ _ _ s i h₀ h₁

end

end SixVertexJams.WindowLowerTail
