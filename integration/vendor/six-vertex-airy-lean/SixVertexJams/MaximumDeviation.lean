import SixVertexJams.ModerateDeviation
import SixVertexJams.MaxTangentProbe
import SixVertexJams.RowEnergyExpansion

/-!
# The maximum deviation above the tangent in Proposition 5.1(ii)
-/

namespace SixVertexJams.Probe

open Set Spectral

noncomputable section

set_option maxHeartbeats 450000 in
/-- Uniform compact-tilt upper tail along the whole discrete tangent. -/
theorem pathTailProbability_maximumDeviation (P : Parameters) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (u M : ℝ), u ∈ Icc a b → 0 ≤ M →
      pathTailProbability P.weights (fun j : Fin (n + 1) => discreteArcticTangent P n u j.val +
        arcticPhaseScale P u * M * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) ≤
      C * Real.exp (-c * M ^ (3 / 2 : ℝ)) := by
  have hIa : Icc (a / 2) b ⊆ Ioi (0 : ℝ) := fun u hu => (half_pos ha).trans_le hu.1
  obtain ⟨kI, K, hkI, hK, _, hMean⟩ := arctic_meanRejection_small_probe P _ isCompact_Icc hIa
  obtain ⟨A, δ₀, hA, hδ₀, hTaylor⟩ := arcticPhase_uniform_expansion P ha hab
  obtain ⟨L, δ₁, hL, hδ₁, hRow⟩ := rowFreeEnergy_uniform_straddle P.weights ha hab
  have hχc : ContinuousOn (arcticPhaseScale P) (Icc a b) :=
    fun u hu => (continuousAt_arcticPhaseScale P (ha.trans_le hu.1)).continuousWithinAt
  obtain ⟨u₀, hu₀, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hχc
  obtain ⟨u₁, hu₁, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hχc
  let m := arcticPhaseScale P u₀
  let h := arcticPhaseScale P u₁
  have hm : 0 < m := arcticPhaseScale_pos P (ha.trans_le hu₀.1)
  have hh : 0 < h := arcticPhaseScale_pos P (ha.trans_le hu₁.1)
  let D := 2 * h ^ 3 / 3 + A + L
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := min (min (a / 2) δ₀) (min (kI / 4) δ₁)
  have hδ : 0 < δ := lt_min (lt_min (half_pos ha) hδ₀)
    (lt_min (div_pos hkI (by norm_num)) hδ₁)
  let ρ := min δ (min 1 (m / (D + 1)))
  have hρ : 0 < ρ := lt_min hδ (lt_min zero_lt_one (div_pos hm (by positivity)))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρD : D * ρ ^ 2 ≤ m := by
    have h := (le_div_iff₀ (by positivity : 0 < D + 1)).mp
      (show ρ ≤ m / (D + 1) from (min_le_right _ _).trans (min_le_right _ _))
    have h' := mul_nonneg (mul_nonneg hD.le hρ.le) (sub_nonneg.mpr hρ₁)
    nlinarith only [h, h', hρ]
  let C := (1 + 2 * K * ρ) * Real.exp (2 * ρ)
  let c := m * ρ * min 1 (Real.sqrt m)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := mul_pos (mul_pos hm hρ) (lt_min zero_lt_one (Real.sqrt_pos.mpr hm))
  refine ⟨C, c, hC, hc, ?_⟩
  intro n u M hu hM
  let N : ℝ := n + 1
  let B := N ^ (1 / 3 : ℝ)
  let H := Real.sqrt M
  let χ := arcticPhaseScale P u
  let d := χ * M * B
  let f (j : Fin (n + 1)) := discreteArcticTangent P n u j.val + d
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hN _
  have hB3 : B ^ 3 = N := by
    rw [show B ^ 3 = N ^ (3 / 3 : ℝ) from pow_one_third_mul hN.le 3, div_self (by norm_num), Real.rpow_one]
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hH2 : H ^ 2 = M := Real.sq_sqrt hM
  have hH3 : H ^ 3 = M ^ (3 / 2 : ℝ) := pow_sqrt hM 3
  have hχ : 0 < χ := arcticPhaseScale_pos P (ha.trans_le hu.1)
  have hmχ : m ≤ χ := hMin hu
  have hχh : χ ≤ h := hMax hu
  change pathTailProbability P.weights f ≤ C * Real.exp (-c * M ^ (3 / 2 : ℝ))
  rw [← hH3]
  by_cases hZero : M = 0
  · have hC1 : 1 ≤ C := by
      change 1 ≤ (1 + 2 * K * ρ) * Real.exp (2 * ρ)
      have hExp := Real.one_le_exp (show 0 ≤ 2 * ρ by positivity)
      exact one_le_mul_of_one_le_of_one_le (by linarith [mul_nonneg hK.le hρ.le]) hExp
    have hH0 : H = 0 := by simp [H, hZero]
    simpa only [hH0, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one] using
      (pathTailProbability_le_one P.weights f).trans hC1
  have hHpos : 0 < H := Real.sqrt_pos.mpr (lt_of_le_of_ne hM (Ne.symm hZero))
  by_cases hTooBig : B ^ 2 < m * M
  · have hf (j : Fin (n + 1)) : N < f j := by
      have htangent : 0 < discreteArcticTangent P n u j.val := by
        have hu' := ha.trans_le hu.1
        have hea := curveAbscissaAtTilt_identity P hu'
        unfold discreteArcticTangent
        rw [hea]
        change 0 < N * (secantMeanAtTilt P u + stepMean P.weights u * curveHeightAtTilt P u) +
          stepMean P.weights u * ((j.val : ℝ) - N * curveHeightAtTilt P u)
        have hv : 0 < stepMean P.weights u :=
          rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2) hu'
        have hj : (0 : ℝ) ≤ j.val := by positivity
        nlinarith only [mul_pos hN (secantMeanAtTilt_pos_lt_one P hu').1, mul_nonneg hv.le hj]
      have hd : N < d := calc
        N = B ^ 2 * B := by rw [← hB3]; ring
        _ < (m * M) * B := mul_lt_mul_of_pos_right hTooBig hB
        _ ≤ d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmχ hM) hB.le
      change N < discreteArcticTangent P n u j.val + d
      linarith
    rw [pathTailProbability_eq_zero_of_above_width P.weights hf]
    positivity
  have hAbove : Real.sqrt m * H ≤ B := by
    apply (sq_le_sq₀ (by positivity) hB.le).mp
    rw [mul_pow, Real.sq_sqrt hm.le, hH2]
    exact le_of_not_gt hTooBig
  let t := ρ * min (H / B) 1
  have ht : 0 < t := mul_pos hρ (lt_min (div_pos hHpos hB) zero_lt_one)
  have htρ : t ≤ ρ := mul_le_of_le_one_right hρ.le (min_le_right _ _)
  have htδ := htρ.trans hρδ
  have hta := htδ.trans ((min_le_left _ _).trans (min_le_left (a / 2) δ₀))
  have ht₀ := htδ.trans ((min_le_left _ _).trans (min_le_right (a / 2) δ₀))
  have ht₁ := htδ.trans ((min_le_right _ _).trans (min_le_right (kI / 4) δ₁))
  have htk := htδ.trans ((min_le_right _ _).trans (min_le_left (kI / 4) δ₁))
  have hmem : u - t ∈ Icc (a / 2) b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hMk : |2 * t| < kI := by rw [abs_of_pos (by positivity)]; linarith
  have hBound := (abs_le.mp (hMean n (u - t) (2 * t) hmem hMk)).2
  rw [abs_of_pos (show 0 < 2 * t by positivity)] at hBound
  have hMean' : Real.exp (-N * arcticRejectionRate P (u - t) (2 * t)) *
        meanRejectionTransform P.weights n (u - t) (2 * t) ≤ 1 + 2 * K * t := by
    change _ at hBound
    linarith
  let Φ := arcticPhase P u (u + t) - arcticPhase P u (u - t)
  let Ψ := |stepLogTransform P.weights (u - t) (2 * t) + 2 * t * stepMean P.weights u|
  have hΦ := (abs_le.mp (hTaylor u hu t (by rwa [abs_of_pos ht])).2).2
  rw [abs_of_pos ht] at hΦ
  have hΨ := (hRow u hu t (by rwa [abs_of_pos ht])).2.2
  rw [abs_of_pos ht] at hΨ
  have hΨ' : Ψ ≤ L * t ^ 3 := by
    simpa only [Ψ, stepLogTransform, show u - t + 2 * t = u + t by ring] using hΨ
  have hPhase : Φ + Ψ ≤ D * t ^ 3 := by
    change Φ - 2 * χ ^ 3 * t ^ 3 / 3 ≤ A * t ^ 5 at hΦ
    have hp : χ ^ 3 ≤ h ^ 3 := by gcongr
    have ht₅ : t ^ 5 ≤ t ^ 3 := by
      apply pow_le_pow_of_le_one ht.le (htρ.trans hρ₁)
      norm_num
    dsimp only [D]
    nlinarith only [hΦ, hΨ', mul_le_mul_of_nonneg_right hp (show 0 ≤ t ^ 3 by positivity),
      mul_le_mul_of_nonneg_left ht₅ hA.le]
  have htC : c * H ^ 3 ≤ m * ρ * H ^ 3 := by
    unfold c
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      (by positivity)
  have htC' : c * H ^ 3 ≤ m * ρ * (Real.sqrt m * H ^ 3) := by
    unfold c
    rw [← mul_assoc]
    gcongr
    exact min_le_right _ _
  have hp : N * D * t ^ 3 - 2 * t * d ≤ -c * H ^ 3 := by
    by_cases hHB : H ≤ B
    · have htEq : t = ρ * (H / B) := by dsimp [t]; rw [min_eq_left ((div_le_one hB).mpr hHB)]
      have hCub : N * D * t ^ 3 = (D * ρ ^ 2) * ρ * H ^ 3 := by
        rw [htEq, ← hB3]
        field_simp
      have hLin : 2 * t * d = 2 * χ * ρ * H ^ 3 := by
        rw [htEq]
        unfold d
        rw [← hH2]
        field_simp
      rw [hCub, hLin]
      nlinarith only [mul_le_mul_of_nonneg_right hρD (show 0 ≤ ρ * H ^ 3 by positivity),
        mul_le_mul_of_nonneg_right hmχ (show 0 ≤ ρ * H ^ 3 by positivity), htC]
    · have hBH : B ≤ H := le_of_not_ge hHB
      have htEq : t = ρ := by dsimp [t]; rw [min_eq_right ((one_le_div hB).mpr hBH), mul_one]
      have hNB : N ≤ M * B := by
        rw [← hB3, ← hH2]
        calc
          B ^ 3 = B ^ 2 * B := by ring
          _ ≤ H ^ 2 * B := by gcongr
      have hMB : Real.sqrt m * H ^ 3 ≤ M * B := by
        rw [← hH2]
        nlinarith only [mul_le_mul_of_nonneg_right hAbove (show 0 ≤ H ^ 2 by positivity)]
      have hMM : N * D * ρ ^ 3 ≤ m * ρ * (M * B) := calc
        _ = (D * ρ ^ 2) * (N * ρ) := by ring
        _ ≤ m * (N * ρ) := mul_le_mul_of_nonneg_right hρD (by positivity)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hNB (show 0 ≤ m * ρ by positivity)]
      have hMD := mul_le_mul_of_nonneg_left hMB (show 0 ≤ m * ρ by positivity)
      have hdχ : m * (M * B) ≤ d := by
        unfold d
        nlinarith only [mul_le_mul_of_nonneg_right hmχ (show 0 ≤ M * B by positivity)]
      rw [htEq]
      nlinarith only [hMM, hMD, htC', mul_le_mul_of_nonneg_left hdχ (show 0 ≤ 2 * ρ by positivity)]
  have hExp : N * (Φ + Ψ) - 2 * t * d ≤ -c * H ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hPhase hN.le
    nlinarith only [h, hp]
  have hFinite := pathTail_le_straddlingPhase P (d := d) (hIa hmem) ht hMean'
  change pathTailProbability P.weights f ≤ (1 + 2 * K * t) *
    Real.exp (2 * t + N * (Φ + Ψ) - 2 * t * d) at hFinite
  refine hFinite.trans ?_
  have he := Real.exp_le_exp.mpr (show 2 * t + N * (Φ + Ψ) - 2 * t * d ≤ 2 * ρ + -c * H ^ 3 by
    linarith only [hExp, htρ])
  rw [Real.exp_add] at he
  unfold C
  rw [mul_assoc (1 + 2 * K * ρ)]
  apply mul_le_mul _ he (Real.exp_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left htρ hK.le]

end

end SixVertexJams.Probe
