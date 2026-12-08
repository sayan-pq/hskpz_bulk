import SixVertexJams.TopLineInterpolation

namespace SixVertexJams.WindowLowerTail

open Set Spectral

noncomputable section

/-- The parabolically rescaled outer curve in (1.13). -/
def topScaledLine (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (u t : ℝ) : ℝ :=
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  let r := N * curveHeightAtTilt P u + arcticTimeScale P u * Q ^ 2 * t
  (outerInterpolation σ r - N * curveAbscissaAtTilt P u -
    stepMean P.weights u * arcticTimeScale P u * Q ^ 2 * t) / (arcticPhaseScale P u * Q)

/-- Pointwise tightness as in Proposition 5.9, with an explicit exponential
tail uniform for times in each bounded interval once the size is large enough.
The tail constants are independent of the time interval. -/
theorem exists_topScaledLine_pointTail (P : Parameters)
    {u₀ u₁ a b C c : ℝ} (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁)
    (ha : a < curveHeightAtTilt P u₀) (hb : curveHeightAtTilt P u₁ < b)
    (hI : Icc a b ⊆ arcticHeightRange P) (hC : 0 < C) (hc : 0 < c)
    (hTail : ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ Icc a b → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * Q ≤ |(outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M))) :
    ∃ C' > 0, ∃ c' > 0, ∀ T : ℝ, 0 ≤ T → ∃ Q₀ > 0,
      ∀ (n : ℕ) (u t M : ℝ), u ∈ Icc u₀ u₁ → |t| ≤ T → 0 ≤ M →
      Q₀ ≤ (n + 1 : ℝ) ^ (1 / 3 : ℝ) →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M + 2 < |topScaledLine P σ u t + t ^ 2|) ≤
        C' * Real.exp (-c' * (M * Real.sqrt M)) := by
  let I := Icc u₀ u₁
  let χ := arcticPhaseScale P
  let τ := arcticTimeScale P
  let y := curveHeightAtTilt P
  have hMono := (curveHeightAtTilt_strictMonoOn P).monotoneOn
  have hY₀₁ : y u₀ ≤ y u₁ := hMono hu₀ (hu₀.trans_le hU) hU
  have hab := ha.le.trans (hY₀₁.trans hb.le)
  have hA : 0 < a := (hI (left_mem_Icc.mpr hab)).1
  have hB : b < 1 := by
    have h := (hI (right_mem_Icc.mpr hab)).2
    linarith only [h, (lowerEndpointAbscissa_pos_lt_one P).1]
  have hCχ : ContinuousOn χ I := fun u hu =>
    (continuousAt_arcticPhaseScale P (hu₀.trans_le hu.1)).continuousWithinAt
  have hCτ : ContinuousOn τ I := fun u hu =>
    (continuousAt_arcticTimeScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨uMin, huMin, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hCχ
  obtain ⟨uMax, huMax, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hCτ
  let m := χ uMin
  let k := τ uMax
  have hm : 0 < m := arcticPhaseScale_pos P (hu₀.trans_le huMin.1)
  have hk : 0 < k := arcticTimeScale_pos P (hu₀.trans_le huMax.1)
  obtain ⟨L, hL, hV⟩ := exists_arcticGraph_lipschitz_bound P hab hI
  let δ := min (y u₀ - a) (b - y u₁) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  refine ⟨2 * C, by positivity, c * m * Real.sqrt m, by positivity, ?_⟩
  intro T hT
  obtain ⟨K, N₀, hK, hN₀, hTaylor⟩ := arcticGraph_parabolic_uniform_size P hu₀ hU hT
  let Q₀ := max (max 1 (L / m)) (max (max K N₀) (max (1 / δ) (k * T / δ)))
  have hQ₀ : 0 < Q₀ := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Q₀, hQ₀, ?_⟩
  intro n u t M hu ht hM hLarge
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  have hN : 0 < N := by positivity
  have hQ : 0 < Q := by positivity
  have hQ1 : 1 ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hLarge
  have hQ3 : Q ^ 3 = N := by
    obtain ⟨_, h⟩ := cubeRoot_of_positive_nat (Nat.succ_pos n)
    simpa only [Q, N, Nat.cast_succ] using h
  have hQ2 : N ^ (2 / 3 : ℝ) = Q ^ 2 := by
    have h := Probe.pow_one_third_mul hN.le 2
    norm_num at h
    exact h.symm
  have hQN : Q ≤ N := by
    rw [← hQ3, pow_succ]
    simpa only [one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hQ1) hQ.le
  have hNT : N₀ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
    (hLarge.trans hQN)
  have hKQ : K ≤ Q := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hLarge
  have hLQ : L ≤ m * Q := by
    have h : L / m ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hLarge
    linarith only [(div_le_iff₀ hm).mp h]
  have hStep : 1 / N ≤ δ := by
    have h : 1 / δ ≤ Q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLarge
    exact (div_le_iff₀ hN).mpr (by linarith only [(div_le_iff₀ hδ).mp (h.trans hQN)])
  have hτ : 0 < τ u := arcticTimeScale_pos P (hu₀.trans_le hu.1)
  have hχ : 0 < χ u := arcticPhaseScale_pos P (hu₀.trans_le hu.1)
  let Y := y u + τ u * Q⁻¹ * t
  let r := N * y u + τ u * Q ^ 2 * t
  have hR : N * Y = r := by
    dsimp only [Y, r]
    rw [← hQ3]
    field_simp [hQ.ne']
  have hShift : |Y - y u| ≤ δ := by
    have h : k * T / δ ≤ Q := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLarge
    have hCap := (div_le_iff₀ hδ).mp h
    dsimp only [Y]
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hτ, abs_inv, abs_of_pos hQ]
    calc
      _ = τ u * |t| / Q := by ring
      _ ≤ k * T / Q := div_le_div_of_nonneg_right
        (mul_le_mul (hMax hu) ht (abs_nonneg _) hk.le) hQ.le
      _ ≤ δ := (div_le_iff₀ hQ).mpr (by linarith only [hCap])
  have hYI : Y ∈ Icc (a + δ) (b - δ) := by
    have hYl := hMono hu₀ (hu₀.trans_le hu.1) hu.1
    have hYr := hMono (hu₀.trans_le hu.1) (hu₀.trans_le hU) hu.2
    have hδ₁ : 2 * δ ≤ y u₀ - a := by dsimp only [δ]; linarith only [min_le_left (y u₀ - a) (b - y u₁)]
    have hδ₂ : 2 * δ ≤ b - y u₁ := by dsimp only [δ]; linarith only [min_le_right (y u₀ - a) (b - y u₁)]
    exact ⟨by linarith only [(abs_le.mp hShift).1, hYl, hδ₁],
      by linarith only [(abs_le.mp hShift).2, hYr, hδ₂]⟩
  obtain ⟨hRows, hYl, hYr⟩ := bracketRowsAtHeight hA hB hδ.le hYI hStep
  rw [show (n + 1 : ℝ) * Y = r from hR] at hRows hYl hYr
  have hr : 0 ≤ r := by
    rw [← hR]
    exact mul_nonneg hN.le (by linarith only [hYI.1, hA, hδ])
  obtain ⟨_, htaylor⟩ := hTaylor u hu t ht N hNT
  have hInv : N ^ (-(1 / 3 : ℝ)) = Q⁻¹ := Real.rpow_neg hN.le _
  rw [hInv, hQ2] at htaylor
  let B := (N * arcticGraph P Y - N * curveAbscissaAtTilt P u -
    stepMean P.weights u * τ u * Q ^ 2 * t) / (χ u * Q) + t ^ 2
  have hB1 : |B| ≤ 1 := htaylor.trans (by
    rw [← div_eq_mul_inv]
    exact (div_le_one hQ).mpr hKQ)
  let E (σ : Configuration (n + 1)) : Prop :=
    L + (m * M) * Q < |outerInterpolation σ r - N * arcticGraph P (r / N)|
  have hYeq : r / N = Y := by rw [← hR]; field_simp
  have hDen : 0 < χ u * Q := mul_pos hχ hQ
  have hBound : ∀ σ : Configuration (n + 1), M + 2 < |topScaledLine P σ u t + t ^ 2| → E σ := by
    intro σ h
    by_contra! hNo
    have hSplit : topScaledLine P σ u t + t ^ 2 =
        (outerInterpolation σ r - N * arcticGraph P Y) / (χ u * Q) + B := by
      unfold topScaledLine B
      ring
    rw [hSplit] at h
    have hNoise : |(outerInterpolation σ r - N * arcticGraph P Y) / (χ u * Q)| ≤ M + 1 := by
      rw [abs_div, abs_of_pos hDen]
      apply (div_le_iff₀ hDen).mpr
      have hmχ := hMin hu
      have h₁ := mul_le_mul_of_nonneg_right hmχ hQ.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ hM
      unfold E at hNo
      rw [hYeq] at hNo
      nlinarith only [hLQ, hNo, h₁, h₂]
    exact (not_lt_of_ge ((abs_add_le _ _).trans (by linarith only [hNoise, hB1]))) h
  refine (probabilityOnConfigurations_mono P.weights hBound).trans ?_
  have hE := interpolated_row_tail_le P hI hL.le hV hTail n hr
    (show 0 ≤ m * M by positivity) hRows hYl hYr
  have hh : -c * ((m * M) * Real.sqrt (m * M)) = -(c * m * Real.sqrt m) * (M * Real.sqrt M) := by
    rw [Real.sqrt_mul hm.le]
    ring
  rw [hh] at hE
  exact hE

end

end SixVertexJams.WindowLowerTail
