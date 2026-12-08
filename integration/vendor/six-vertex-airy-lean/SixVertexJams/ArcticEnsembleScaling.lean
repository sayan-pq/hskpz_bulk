import SixVertexJams.TopLineProbeAlignment
import SixVertexJams.BrownianGibbs
import SixVertexJams.TopLineCompactTightness

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

/-- The one-based column of rank (j) after completed row (r).
Ranks are indexed from the rightmost path. -/
def rankPosition {N : ℕ} (σ : Configuration N) (j r : ℕ) : ℤ :=
  if h : j < r ∧ r ≤ N then
    ((Resampling.coordinate (Configuration.pathCoordinatesEquiv N σ) h.2 h.1).val : ℤ) + 1
  else 0

@[simp] theorem rankPosition_zero_rank {N : ℕ} (σ : Configuration N) (r : ℕ) :
    rankPosition σ 0 r = outerPosition σ r := rfl

@[simp] theorem rankPosition_zero_row {N : ℕ} (σ : Configuration N) (j : ℕ) :
    rankPosition σ j 0 = 0 := by simp [rankPosition]

theorem rankPosition_strict {N : ℕ} (σ : Configuration N) {j r : ℕ} (hj : j + 1 < r) (hr : r ≤ N) :
    rankPosition σ (j + 1) r < rankPosition σ j r := by
  have hj' : j < r := by omega
  rw [rankPosition, dif_pos ⟨hj, hr⟩, rankPosition, dif_pos ⟨hj', hr⟩, add_lt_add_iff_right]
  exact_mod_cast Resampling.coordinate_order (Configuration.pathCoordinatesEquiv N σ) hr hj

theorem rankPosition_antitone_succ {N : ℕ} (σ : Configuration N) (j r : ℕ) :
    rankPosition σ (j + 1) r ≤ rankPosition σ j r := by
  by_cases hr : r ≤ N
  · by_cases hj : j + 1 < r
    · exact (rankPosition_strict σ hj hr).le
    · rw [rankPosition, dif_neg (fun h => hj h.1)]
      by_cases h : j < r
      · rw [rankPosition, dif_pos ⟨h, hr⟩]
        positivity
      · rw [rankPosition, dif_neg (fun h' => h h'.1)]
  · simp [rankPosition, hr]

private def rankIncrement {N : ℕ} (σ : Configuration N) (j : ℕ) (i : Fin N) : ℝ :=
  (rankPosition σ j (i.val + 1) : ℝ) - (rankPosition σ j i.val : ℝ)

/-- Continuous affine interpolation, extended constantly outside the grid. -/
def rankInterpolation {N : ℕ} (σ : Configuration N) (j : ℕ) (r : ℝ) : ℝ :=
  rawWalkInterpolation (rankIncrement σ j) r

theorem continuous_rankInterpolation {N : ℕ} (σ : Configuration N) (j : ℕ) :
    Continuous (rankInterpolation σ j) := continuous_rawWalkInterpolation _

@[simp] theorem rankInterpolation_row {N : ℕ} (σ : Configuration N) (j : ℕ) {r : ℕ} (hr : r ≤ N) :
    rankInterpolation σ j r = (rankPosition σ j r : ℝ) := by
  unfold rankInterpolation
  rw [rawWalkInterpolation_nat]
  induction r with
  | zero => simp [realPrefix_zero]
  | succ r ih =>
      rw [realPrefix_succ _ (⟨r, hr⟩ : Fin N), ih (Nat.le_of_succ_le hr)]
      unfold rankIncrement
      ring

theorem rankInterpolation_between {N : ℕ} (σ : Configuration N) (j r : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) (hr : r < N) :
    rankInterpolation σ j ((r : ℝ) + θ) =
      (1 - θ) * (rankPosition σ j r : ℝ) + θ * (rankPosition σ j (r + 1) : ℝ) := by
  have h := rawWalkInterpolation_between (rankIncrement σ j) r hθ
  change rankInterpolation σ j ((r : ℝ) + θ) =
    (1 - θ) * rankInterpolation σ j r + θ * rankInterpolation σ j (r + 1 : ℕ) at h
  rwa [rankInterpolation_row σ j hr.le, rankInterpolation_row σ j (Nat.succ_le_of_lt hr)] at h

theorem rankInterpolation_gap {N : ℕ} (σ : Configuration N) {j : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hj : j + 1 < ⌊r⌋₊) (hN : r < N) :
    rankInterpolation σ (j + 1) r + 1 ≤ rankInterpolation σ j r := by
  let q := ⌊r⌋₊
  let θ := r - (q : ℝ)
  have hθ : θ ∈ Icc 0 1 := bracket_weight hr
  have hq : q < N := by exact_mod_cast (Nat.floor_le hr).trans_lt hN
  have he : (q : ℝ) + θ = r := by dsimp [θ]; ring
  rw [← he, rankInterpolation_between σ (j + 1) q hθ hq, rankInterpolation_between σ j q hθ hq]
  have hf (s : ℕ) (hjs : j + 1 < s) (hs : s ≤ N) :
      (rankPosition σ (j + 1) s : ℝ) + 1 ≤ (rankPosition σ j s : ℝ) := by
    have h := rankPosition_strict σ hjs hs
    exact_mod_cast (show rankPosition σ (j + 1) s + 1 ≤ rankPosition σ j s by omega)
  have h0 := mul_le_mul_of_nonneg_left (hf q hj hq.le) (sub_nonneg.mpr hθ.2)
  have h1 := mul_le_mul_of_nonneg_left (hf (q + 1) (by omega) (Nat.succ_le_of_lt hq)) hθ.1
  linarith only [h0, h1]

theorem rankInterpolation_zero_rank {N : ℕ} (σ : Configuration N) {r : ℝ}
    (hr : 0 ≤ r) (hN : r < N) :
    rankInterpolation σ 0 r = outerInterpolation σ r := by
  let q := ⌊r⌋₊
  let θ := r - (q : ℝ)
  have hq : q < N := by exact_mod_cast (Nat.floor_le hr).trans_lt hN
  have hθ : θ ∈ Icc 0 1 := bracket_weight hr
  have he : (q : ℝ) + θ = r := by dsimp [θ]; ring
  calc
    rankInterpolation σ 0 r =
        (1 - θ) * (rankPosition σ 0 q : ℝ) + θ * (rankPosition σ 0 (q + 1) : ℝ) := by
      rw [← he, rankInterpolation_between σ 0 q hθ hq]
    _ = outerInterpolation σ r := by simp only [rankPosition_zero_rank]; rfl

/-- The ordered configuration paths in the time and height coordinates of
(1.13), defined on the real line by continuous interpolation. -/
def arcticEnsemble (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (u : ℝ) :
    LineEnsemble.Ensemble :=
  let N : ℝ := n + 1
  let H := probeTimeScale P n u
  let Q := probeVerticalScale P n u
  let c := probeRowCenter P n u
  fun j => ⟨fun t => (rankInterpolation σ j (c + H * t) - N * curveAbscissaAtTilt P u -
    stepMean P.weights u * H * t) / Q,
    ((((continuous_rankInterpolation σ j).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      continuous_const).sub (continuous_const.mul continuous_id)).div_const _⟩

def arcticRowTime (P : Parameters) (n : ℕ) (u t : ℝ) : ℝ :=
  probeRowCenter P n u + probeTimeScale P n u * t

theorem arcticEnsemble_grid (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (j : ℕ) {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : r ≤ n + 1) :
    arcticEnsemble P σ u j (probeGridTime (probeTimeScale P n u) (probeRowCenter P n u) r) =
      ((rankPosition σ j r : ℝ) - (n + 1 : ℝ) * curveAbscissaAtTilt P u -
        stepMean P.weights u * ((r : ℝ) - probeRowCenter P n u)) / probeVerticalScale P n u := by
  have hH : probeTimeScale P n u ≠ 0 := (probeTimeScale_pos P n hu).ne'
  let H := probeTimeScale P n u
  let c := probeRowCenter P n u
  have he : H * (((r : ℝ) - c) / H) = (r : ℝ) - c := mul_div_cancel₀ _ hH
  simp only [arcticEnsemble, ContinuousMap.coe_mk, probeGridTime]
  rw [mul_assoc (stepMean P.weights u), he, show c + ((r : ℝ) - c) = r by ring,
    rankInterpolation_row σ j hr]

theorem arcticEnsemble_top (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    {u t : ℝ} (hr : 0 ≤ arcticRowTime P n u t) (hN : arcticRowTime P n u t < n + 1) :
    arcticEnsemble P σ u 0 t = topScaledLine P σ u t := by
  have hN' : arcticRowTime P n u t < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hRank := rankInterpolation_zero_rank σ hr hN'
  simp only [arcticRowTime, probeRowCenter, probeTimeScale, Nat.cast_add, Nat.cast_one] at hRank
  have hpow : (n + 1 : ℝ) ^ (2 / 3 : ℝ) =
      ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  simp only [arcticEnsemble, ContinuousMap.coe_mk, topScaledLine, probeRowCenter, probeTimeScale,
    probeVerticalScale, Nat.cast_add, Nat.cast_one]
  rw [hRank, hpow]
  ring

theorem arcticEnsemble_gap (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (j : ℕ) {u t : ℝ} (hu : 0 < u)
    (hr : 0 ≤ arcticRowTime P n u t) (hj : j + 1 < ⌊arcticRowTime P n u t⌋₊)
    (hN : arcticRowTime P n u t < n + 1) :
    arcticEnsemble P σ u (j + 1) t + (probeVerticalScale P n u)⁻¹ ≤ arcticEnsemble P σ u j t := by
  have hN' : arcticRowTime P n u t < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have h' := rankInterpolation_gap σ hr hj hN'
  unfold arcticRowTime at h'
  have hQ := probeVerticalScale_pos P n hu
  change (_ - _ - _) / probeVerticalScale P n u + (probeVerticalScale P n u)⁻¹ ≤
    (_ - _ - _) / probeVerticalScale P n u
  rw [← one_div, ← add_div, div_le_div_iff_of_pos_right hQ]
  linarith only [h']

/-- Every fixed rank is present throughout a bounded rescaled interval,
uniformly for tilts in a compact positive interval. -/
theorem eventually_arcticRowTime_in_rank_range (P : Parameters) {u₀ u₁ T : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁, ∀ t : ℝ, |t| ≤ T →
      0 ≤ arcticRowTime P n u t ∧ m + 1 < ⌊arcticRowTime P n u t⌋₊ ∧
        arcticRowTime P n u t < n + 1 := by
  let I := Icc u₀ u₁
  let h := curveHeightAtTilt P
  let τ := arcticTimeScale P
  have h0 : 0 < h u₀ := (curveHeightAtTilt_mem_unit P hu₀).1
  have h1 : h u₁ < 1 := (curveHeightAtTilt_mem_unit P (hu₀.trans_le hU)).2
  let δ := min (h u₀) (1 - h u₁) / 2
  have hδ : 0 < δ := half_pos (lt_min h0 (sub_pos.mpr h1))
  have hδ0 : 2 * δ ≤ h u₀ := by dsimp [δ]; linarith only [min_le_left (h u₀) (1 - h u₁)]
  have hδ1 : h u₁ + 2 * δ ≤ 1 := by dsimp [δ]; linarith only [min_le_right (h u₀) (1 - h u₁)]
  have hMono := (curveHeightAtTilt_strictMonoOn P).monotoneOn
  have hC : ContinuousOn τ I := fun u hu =>
    (continuousAt_arcticTimeScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨v, hv, hV⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hC
  let Q₀ : ℝ := max 1 (max (τ v * T / δ) ((m + 2 : ℝ) / δ))
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hQ : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN
  filter_upwards [hQ.eventually_ge_atTop Q₀] with n hn
  intro u hu t ht
  let N := (n + 1 : ℝ)
  let Q := N ^ (1 / 3 : ℝ)
  have hNpos : 0 < N := by positivity
  have hQone : 1 ≤ Q := (le_max_left _ _).trans hn
  have hQ3 : Q ^ 3 = N := by
    obtain ⟨_, hQ3⟩ := cubeRoot_of_positive_nat (Nat.succ_pos n)
    simpa only [Q, N, Nat.cast_succ] using hQ3
  have hQN : Q ≤ N := by
    rw [← hQ3]
    simpa only [pow_one] using (pow_le_pow_right₀ hQone (by decide : 1 ≤ 3))
  have hQ2 : N ^ (2 / 3 : ℝ) = Q ^ 2 := by
    dsimp only [Q]
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast hNpos.le]
  have hτ : 0 < τ u := arcticTimeScale_pos P (hu₀.trans_le hu.1)
  have hV' : τ u ≤ τ v := hV hu
  have hD : τ v * T ≤ δ * Q := by
    have h := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    linarith only [h]
  have hM : (m + 2 : ℝ) ≤ N * δ := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    linarith only [h, mul_le_mul_of_nonneg_right hQN hδ.le]
  have hShift : |τ u * Q ^ 2 * t| ≤ N * δ := by
    rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg (sq_nonneg Q)]
    calc
      _ ≤ τ v * T * Q ^ 2 := by
        have hQn := sq_nonneg Q
        have ha := mul_le_mul_of_nonneg_right hV' hT
        have hb := mul_le_mul_of_nonneg_left ht hτ.le
        convert mul_le_mul_of_nonneg_right (hb.trans ha) hQn using 1; ring
      _ ≤ δ * Q * Q ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg Q)
      _ = N * δ := by rw [← hQ3]; ring
  have hLo : h u₀ ≤ h u := hMono hu₀ (hu₀.trans_le hu.1) hu.1
  have hHi : h u ≤ h u₁ := hMono (hu₀.trans_le hu.1) (hu₀.trans_le hU) hu.2
  have hRow : arcticRowTime P n u t = N * h u + τ u * Q ^ 2 * t := by
    simp only [arcticRowTime, probeRowCenter, probeTimeScale, Nat.cast_add, Nat.cast_one, N, h, τ]
    rw [show (n + 1 : ℝ) ^ (2 / 3 : ℝ) = Q ^ 2 from hQ2]
  have hLower : N * δ ≤ arcticRowTime P n u t := by
    rw [hRow]
    linarith only [(abs_le.mp hShift).1,
      mul_le_mul_of_nonneg_left (hδ0.trans hLo) hNpos.le]
  have hUpper : arcticRowTime P n u t < N := by
    rw [hRow]
    linarith only [(abs_le.mp hShift).2, mul_le_mul_of_nonneg_left hHi hNpos.le,
      mul_le_mul_of_nonneg_left hδ1 hNpos.le, mul_pos hNpos hδ]
  refine ⟨(mul_nonneg hNpos.le hδ.le).trans hLower, ?_, hUpper⟩
  have hc : ((m + 2 : ℕ) : ℝ) ≤ arcticRowTime P n u t := by
    push_cast
    exact hM.trans hLower
  exact (Nat.le_floor hc : m + 2 ≤ ⌊arcticRowTime P n u t⌋₊)

/-- Compact height tightness of the first curve in the continuous ensemble. -/
theorem arcticEnsemble_top_compact_height_tight (P : Parameters) {u₀ u₁ T : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        ∃ t : ℝ, |t| ≤ T ∧ H < |arcticEnsemble P σ u 0 t|) < ε := by
  obtain ⟨K, hK, hB⟩ := topCompactDeviation_tight P hu₀ hU hT hε
  refine ⟨K, hK, ?_⟩
  filter_upwards [hB, eventually_arcticRowTime_in_rank_range P hu₀ hU hT 0] with n hBound hRows
  intro u hu
  apply lt_of_le_of_lt (probabilityOnConfigurations_mono P.weights ?_) (hBound u hu)
  rintro σ ⟨t, ht, hBad⟩
  obtain ⟨hr, -, hN⟩ := hRows u hu t ht
  exact ⟨t, ht, arcticEnsemble_top P σ hr hN ▸ hBad⟩

theorem rankPosition_eq_block_extract {N m n : ℕ} (B : Resampling.Block N m n)
    (σ : Configuration N) (j : Fin (m + 1)) (t : Fin (n + 1)) :
    rankPosition σ (B.absRank j) (B.absRow t) =
      RowBridge.column 0 (B.extract (Configuration.pathCoordinatesEquiv N σ) (j, t)) + 1 := by
  rw [rankPosition, dif_pos ⟨B.absRank_lt_absRow j t, B.absRow_le t⟩]
  simp [RowBridge.column, Resampling.Block.extract]

theorem rankPosition_eq_block_lower_wall {N m n : ℕ} (B : Resampling.Block N m n)
    (σ : Configuration N) (t : Fin (n + 1)) (h : B.lowerRank < B.absRow t) :
    rankPosition σ B.lowerRank (B.absRow t) =
      (B.data (Configuration.pathCoordinatesEquiv N σ)).lower.height t + 1 := by
  rw [rankPosition, dif_pos ⟨h, B.absRow_le t⟩]
  simp [Resampling.Block.data, Resampling.Block.lowerColumn, h]

end

end SixVertexJams.WindowLowerTail
