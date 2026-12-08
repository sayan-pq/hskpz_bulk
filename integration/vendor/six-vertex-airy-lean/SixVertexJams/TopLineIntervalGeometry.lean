import SixVertexJams.TopLinePointTightness

namespace SixVertexJams.WindowLowerTail

open Set Spectral

noncomputable section

/-- The lattice row corresponding to the rescaled time. -/
def topScaledRow (P : Parameters) (n : ℕ) (u t : ℝ) : ℝ :=
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  N * curveHeightAtTilt P u + arcticTimeScale P u * Q ^ 2 * t

/-- The inverse time coordinate at a lattice row. -/
def topScaledTimeAtRow (P : Parameters) (n : ℕ) (u r : ℝ) : ℝ :=
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  (r - N * curveHeightAtTilt P u) / (arcticTimeScale P u * Q ^ 2)

theorem topScaledRow_inverse (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) (r : ℝ) :
    topScaledRow P n u (topScaledTimeAtRow P n u r) = r := by
  have hτ := arcticTimeScale_pos P hu
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hQ : 0 < (n + 1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  unfold topScaledRow topScaledTimeAtRow
  dsimp only
  field_simp
  ring

theorem topScaledLine_eq_tangent (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (u t : ℝ) :
    topScaledLine P σ u t =
      (outerInterpolation σ (topScaledRow P n u t) -
        Probe.discreteArcticTangent P n u (topScaledRow P n u t)) /
        (arcticPhaseScale P u * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) := by
  unfold topScaledLine topScaledRow Probe.discreteArcticTangent
  dsimp only
  congr 1
  ring

@[simp] theorem outerInterpolation_natCast {N : ℕ} (σ : Configuration N) (r : ℕ) :
    outerInterpolation σ (r : ℝ) = outerPosition σ r := by
  simp [outerInterpolation]

theorem topScaledLine_at_integer (P : Parameters) {n : ℕ}
    (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) (r : ℕ) :
    topScaledLine P σ u (topScaledTimeAtRow P n u r) =
      ((outerPosition σ r : ℝ) - Probe.discreteArcticTangent P n u r) /
        (arcticPhaseScale P u * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) := by
  rw [topScaledLine_eq_tangent, topScaledRow_inverse P n hu, outerInterpolation_natCast]

/-- The integer endpoints used for compact interval tightness. -/
structure TopLineInterval (P : Parameters) (n : ℕ) (u T K L₀ : ℝ) where
  left : ℕ
  right : ℕ
  left_pos : 0 < left
  wide : left + 1 < right
  right_le : right ≤ n + 1
  left_time : |topScaledTimeAtRow P n u left| ≤ T + 2
  right_time : |topScaledTimeAtRow P n u right| ≤ T + 2
  long : L₀ ≤ ((right - left : ℕ) : ℝ)
  length_le : ((right - left : ℕ) : ℝ) ≤ K * ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2
  brackets : ∀ t : ℝ, |t| ≤ T →
    left ≤ ⌊topScaledRow P n u t⌋₊ ∧ ⌊topScaledRow P n u t⌋₊ + 1 ≤ right

set_option maxHeartbeats 400000 in
/-- Integer rows surrounding the rescaled compact interval, with endpoint
times in a fixed larger compact interval and length of order `N^(2/3)`. -/
theorem exists_topLineInterval (P : Parameters) {u₀ u₁ T L₀ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) (hL₀ : 0 < L₀) :
    ∃ K > 0, ∃ Q₀ > 0, ∀ (n : ℕ) (u : ℝ), u ∈ Icc u₀ u₁ →
      Q₀ ≤ (n + 1 : ℝ) ^ (1 / 3 : ℝ) → Nonempty (TopLineInterval P n u T K L₀) := by
  let τ := arcticTimeScale P
  let y := curveHeightAtTilt P
  have hτC : ContinuousOn τ (Icc u₀ u₁) :=
    fun u hu => (continuousAt_arcticTimeScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨l, hl, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hτC
  obtain ⟨r, hr, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hτC
  let m := τ l
  let M := τ r
  have hm : 0 < m := arcticTimeScale_pos P (hu₀.trans_le hl.1)
  have hM : 0 < M := arcticTimeScale_pos P (hu₀.trans_le hr.1)
  have hy₀ : 0 < y u₀ := (curveHeightAtTilt_mem_range P hu₀).1
  have hy₁ : y u₁ < 1 := by
    have h := (curveHeightAtTilt_mem_range P (hu₀.trans_le hU)).2
    linarith only [h, (lowerEndpointAbscissa_pos_lt_one P).1]
  let δ := min (y u₀) (1 - y u₁) / 2
  have hδ : 0 < δ := half_pos (lt_min hy₀ (sub_pos.mpr hy₁))
  let K := 2 * M * (T + 1) + 2
  have hK : 0 < K := by positivity
  let Q₀ := max (max 1 (1 / δ)) (max (M * (T + 1) / δ) ((L₀ + 2) / m))
  have hQ₀ : 0 < Q₀ := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K, hK, Q₀, hQ₀, ?_⟩
  intro n u hu hLarge
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  have hN : 0 < N := by positivity
  have hQ : 0 < Q := by positivity
  have hQ1 : 1 ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hLarge
  have hQ3 : Q ^ 3 = N := by
    obtain ⟨_, h⟩ := cubeRoot_of_positive_nat (Nat.succ_pos n)
    simpa only [Q, N, Nat.cast_succ] using h
  have hQsq : Q ≤ Q ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hQ1 hQ.le]
  have hQ2 : 1 ≤ Q ^ 2 := hQ1.trans hQsq
  have hQN : Q ≤ N := by
    rw [← hQ3, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ2 hQ.le
  have hNδ : 1 ≤ δ * N := by
    have hc : 1 / δ ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hLarge
    have h := (div_le_iff₀ hδ).mp (hc.trans hQN)
    linarith only [h]
  have hτQ : L₀ + 2 ≤ τ u * Q ^ 2 := by
    have hc : (L₀ + 2) / m ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hLarge
    have hh : L₀ + 2 ≤ Q * m := (div_le_iff₀ hm).mp hc
    calc
      _ ≤ Q * m := hh
      _ ≤ Q ^ 2 * τ u := mul_le_mul hQsq (hMin hu) hm.le (by positivity)
      _ = _ := mul_comm _ _
  have hDen : 0 < τ u * Q ^ 2 := by linarith only [hτQ, hL₀]
  have hτ : 0 < τ u := hm.trans_le (hMin hu)
  have hShift : τ u * Q ^ 2 * (T + 1) ≤ δ * N := by
    have hc : M * (T + 1) / δ ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hLarge
    have h := (div_le_iff₀ hδ).mp hc
    rw [← hQ3, pow_succ]
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg Q)
    have h₁ := mul_le_mul_of_nonneg_right (hMax hu) (show 0 ≤ Q ^ 2 * (T + 1) by positivity)
    nlinarith only [hh, h₁]
  have hMono := (curveHeightAtTilt_strictMonoOn P).monotoneOn
  have hLow := hMono hu₀ (hu₀.trans_le hu.1) hu.1
  have hHigh := hMono (hu₀.trans_le hu.1) (hu₀.trans_le hU) hu.2
  have hδL : 2 * δ ≤ y u := by
    have h := min_le_left (y u₀) (1 - y u₁)
    dsimp only [δ]
    linarith only [h, hLow]
  have hδR : y u ≤ 1 - 2 * δ := by
    have h := min_le_right (y u₀) (1 - y u₁)
    dsimp only [δ]
    linarith only [h, hHigh]
  let xL := N * y u - τ u * Q ^ 2 * (T + 1)
  let xR := N * y u + τ u * Q ^ 2 * (T + 1)
  have hxL : 1 ≤ xL := by
    dsimp only [xL]
    nlinarith only [hNδ, hShift, mul_le_mul_of_nonneg_left hδL hN.le]
  have hxR : xR + 1 ≤ N := by
    dsimp only [xR]
    nlinarith only [hNδ, hShift, mul_le_mul_of_nonneg_left hδR hN.le]
  have hxR0 : 0 ≤ xR := by
    have hyu : 0 ≤ y u := by linarith only [hδL, hδ]
    dsimp only [xR]
    positivity
  let s := ⌊xL⌋₊
  let t := ⌊xR⌋₊ + 1
  have hs : 1 ≤ s := (Nat.le_floor_iff (zero_le_one.trans hxL)).mpr (by simpa using hxL)
  have hs₁ : (s : ℝ) ≤ xL := Nat.floor_le (zero_le_one.trans hxL)
  have hs₂ : xL ≤ (s : ℝ) + 1 := (Nat.lt_floor_add_one xL).le
  have ht₁ : xR ≤ (t : ℝ) := by simpa only [t, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one xR).le
  have ht₂ : (t : ℝ) ≤ xR + 1 := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using add_le_add_right (Nat.floor_le hxR0) 1
  have ht : t ≤ n + 1 := by
    have hc : (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using ht₂.trans hxR
    exact_mod_cast hc
  have hSep : L₀ + 2 ≤ (t : ℝ) - s := by
    have hBig : τ u * Q ^ 2 ≤ τ u * Q ^ 2 * (T + 1) := by
      have h := mul_le_mul_of_nonneg_left (by linarith only [hT] : (1 : ℝ) ≤ T + 1) hDen.le
      simpa only [mul_one] using h
    dsimp only [xL] at hs₁
    dsimp only [xR] at ht₁
    linarith only [hτQ, hBig, hs₁, ht₁, hL₀]
  have hWide : s + 1 < t := by
    have hh : ((s + 1 : ℕ) : ℝ) < t := by push_cast; linarith only [hSep, hL₀]
    exact_mod_cast hh
  refine ⟨⟨s, t, hs, hWide, ht, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change |((s : ℝ) - N * y u) / (τ u * Q ^ 2)| ≤ T + 2
    rw [abs_div, abs_of_pos hDen]
    apply (div_le_iff₀ hDen).mpr
    dsimp only [xL] at hs₁ hs₂
    rw [abs_le]
    constructor <;> nlinarith only [hs₁, hs₂, hτQ, hL₀, hT]
  · change |((t : ℝ) - N * y u) / (τ u * Q ^ 2)| ≤ T + 2
    rw [abs_div, abs_of_pos hDen]
    apply (div_le_iff₀ hDen).mpr
    dsimp only [xR] at ht₁ ht₂
    rw [abs_le]
    constructor <;> nlinarith only [ht₁, ht₂, hτQ, hL₀, hT]
  · rw [Nat.cast_sub (by omega : s ≤ t)]
    linarith only [hSep]
  · rw [Nat.cast_sub (by omega : s ≤ t)]
    have hh := mul_le_mul_of_nonneg_right (hMax hu) (show 0 ≤ Q ^ 2 * (T + 1) by positivity)
    dsimp only [xL] at hs₂
    dsimp only [xR] at ht₂
    change (t : ℝ) - s ≤ (2 * M * (T + 1) + 2) * Q ^ 2
    nlinarith only [hh, hs₂, ht₂, hQ2]
  · intro w hw
    have hL : xL ≤ topScaledRow P n u w := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hDen.le
      unfold topScaledRow
      dsimp only [xL, y, τ, Q, N]
      linarith only [h, hDen]
    have hR : topScaledRow P n u w ≤ xR := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hDen.le
      unfold topScaledRow
      dsimp only [xR, y, τ, Q, N]
      linarith only [h, hDen]
    exact ⟨Nat.floor_mono hL, Nat.succ_le_succ (Nat.floor_mono hR)⟩

end

end SixVertexJams.WindowLowerTail
