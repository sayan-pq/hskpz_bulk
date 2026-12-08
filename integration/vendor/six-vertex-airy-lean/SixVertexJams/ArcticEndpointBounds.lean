import SixVertexJams.ArcticChordMargins
import SixVertexJams.CurveAllRegimes
import SixVertexJams.ArcticProbeMeanVariance

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology

noncomputable section

theorem arcticBlock_start_le_finish {N m d : ℕ} (B : Resampling.Block N m d)
    (σ : Configuration N) (j : Fin (m + 1)) :
    (B.data (Configuration.pathCoordinatesEquiv N σ)).start j ≤
      (B.data (Configuration.pathCoordinatesEquiv N σ)).finish j := by
  let X := Configuration.pathCoordinatesEquiv N σ
  let x := B.extract X
  let D := B.data X
  have h := (B.compatible_iff_allowed X x).mp (B.extract_compatible rfl)
  have hstep : ∀ i : Fin d, x (j, i.castSucc) ≤ x (j, i.succ) :=
    fun i => h (.step j i)
  have hmono : Monotone (fun t : Fin (d + 1) => x (j, t)) := Fin.monotone_iff_le_succ.mpr hstep
  simpa only [show x (j, 0) = D.start j from h (.start j),
    show x (j, Fin.last d) = D.finish j from h (.finish j)]
    using hmono (Fin.zero_le (Fin.last d))

/-- Exact inversion of an arctic grid height to a zero-based block
column. -/
theorem arcticBlock_column_eq {n m d : ℕ} (P : Parameters) (B : Resampling.Block (n + 1) m d)
    (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) (j : Fin (m + 1)) (t : Fin (d + 1)) :
    (column 0 (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ) (j, t)) : ℝ) + 1 =
      (n + 1 : ℝ) * curveAbscissaAtTilt P u +
      stepMean P.weights u * (probeTimeScale P n u * arcticGridTime P n u (B.absRow t)) +
      probeVerticalScale P n u * arcticEnsemble P σ u (B.absRank j)
        (arcticGridTime P n u (B.absRow t)) := by
  have h₁ := arcticEnsemble_grid P σ (B.absRank j) hu (B.absRow_le t)
  have h₂ := (eq_div_iff (probeVerticalScale_pos P n hu).ne').mp h₁
  have h₃ := arcticRowTime_grid P n hu (B.absRow t)
  rw [rankPosition_eq_block_extract B σ j t, Int.cast_add, Int.cast_one] at h₂
  change arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u (B.absRow t)) * _ = _ at h₂
  unfold arcticRowTime at h₃
  rw [show probeTimeScale P n u * arcticGridTime P n u (B.absRow t) =
      (B.absRow t : ℝ) - probeRowCenter P n u by linarith only [h₃]]
  linarith only [h₂]

/-- The raw endpoint slope differs from the tangent drift by the
rescaled endpoint increment divided by the lattice duration. -/
theorem arcticBlock_chordSlope_eq {n m d : ℕ} (P : Parameters) (B : Resampling.Block (n + 1) m d)
    (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) (hd : 0 < d) (j : Fin (m + 1)) :
    let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
    chordSlope D j = stepMean P.weights u + probeVerticalScale P n u / d *
      (arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.endRow) -
       arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.firstRow)) := by
  dsimp only
  let X := Configuration.pathCoordinatesEquiv (n + 1) σ
  let D := B.data X
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ := (probeVerticalScale_pos P n hu).ne'
  have hl := arcticBlock_extract_grid B P σ hu j (0 : Fin (d + 1))
  have hr := arcticBlock_extract_grid B P σ hu j (Fin.last d)
  rw [show B.absRow (0 : Fin (d + 1)) = B.firstRow by simp [Resampling.Block.absRow]] at hl
  rw [show B.absRow (Fin.last d) = B.endRow by simp [Resampling.Block.absRow, Resampling.Block.endRow]] at hr
  rw [hl, hr]
  change chordSlope D j = _ + _ / _ * (rescaleColumn _ _ _ _ (column 0 (D.finish j)) -
    rescaleColumn _ _ _ _ (column 0 (D.start j)))
  unfold chordSlope rescaleColumn column
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Fin.val_last, zero_add, Int.cast_natCast]
  rw [Nat.cast_sub (arcticBlock_start_le_finish B σ j)]
  field_simp [hd₀, hQ]
  ring

theorem exists_stepMean_compact_margin (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) :
    ∃ α > 0, ∃ β > 0, ∀ u ∈ Icc u₀ u₁, 2 * α ≤ stepMean P.weights u ∧ stepMean P.weights u + α ≤ β := by
  let v := stepMean P.weights
  have hC : ContinuousOn v (Icc u₀ u₁) := fun u hu =>
    (hasDerivAt_stepMean P.weights (hu₀.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨l, hl, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hC
  obtain ⟨r, hr, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hC
  have hp (u) (hu : u ∈ Icc u₀ u₁) : 0 < v u := by
    dsimp [v]
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) (hu₀.trans_le hu.1)
  refine ⟨v l / 2, half_pos (hp l hl), v r + v l / 2, add_pos (hp r hr) (half_pos (hp l hl)), ?_⟩
  intro u hu
  change 2 * (v l / 2) ≤ v u ∧ v u + v l / 2 ≤ v r + v l / 2
  exact ⟨(show 2 * (v l / 2) = v l by ring).le.trans (hMin hu), add_le_add_right (hMax hu) _⟩

/-- Uniform square-root-of-duration estimate in the actual arctic
vertical scale. -/
theorem exists_sqrt_lattice_duration_le_arctic (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) : ∃ L > 0, ∀ n d : ℕ, ∀ u ∈ Icc u₀ u₁,
      Real.sqrt d / probeVerticalScale P n u ≤ L * Real.sqrt (d / probeTimeScale P n u) := by
  let ν := rowVariance ((P.weights.c / P.weights.b) ^ 2)
  have hq := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) (2 : ℕ)
  have hC : ContinuousOn ν (Icc u₀ u₁) := fun u hu =>
    (differentiableAt_rowVariance hq (hu₀.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hC
  have hvp : 0 < ν v := rowVariance_pos hq (hu₀.trans_le hv.1)
  let L := Real.sqrt (2 / ν v)
  have hL : 0 < L := Real.sqrt_pos.2 (div_pos two_pos hvp)
  refine ⟨L, hL, ?_⟩
  intro n d u hu
  have hUp := hu₀.trans_le hu.1
  have hH := probeTimeScale_pos P n hUp
  have hQ := probeVerticalScale_pos P n hUp
  have hs : 0 ≤ (d : ℝ) / probeTimeScale P n u := div_nonneg (Nat.cast_nonneg _) hH.le
  have hVar := variance_mul_probeTimeScale P n hUp
  change ν u * probeTimeScale P n u = 2 * probeVerticalScale P n u ^ 2 at hVar
  have hvar : ν v * probeTimeScale P n u ≤ 2 * probeVerticalScale P n u ^ 2 :=
    (mul_le_mul_of_nonneg_right (hMin hu) hH.le).trans_eq hVar
  have heq : (Real.sqrt ↑d / probeVerticalScale P n u) ^ 2 =
      (d : ℝ) / probeVerticalScale P n u ^ 2 := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_sq_le_sq _ (mul_nonneg hL.le (Real.sqrt_nonneg _))
  rw [heq, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (div_nonneg two_pos.le hvp.le)]
  apply (div_le_iff₀ (pow_pos hQ _)).2
  have he : 2 / ν v * ((d : ℝ) / probeTimeScale P n u) * probeVerticalScale P n u ^ 2 =
      (d : ℝ) * ((2 * probeVerticalScale P n u ^ 2) / (ν v * probeTimeScale P n u)) := by
    field_simp [hvp.ne', hH.ne']
  rw [he]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) ((one_le_div (mul_pos hvp hH)).2 hvar)

end

end SixVertexJams.WindowLowerTail
