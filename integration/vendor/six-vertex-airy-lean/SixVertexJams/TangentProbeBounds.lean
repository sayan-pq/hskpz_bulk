import SixVertexJams.PhaseExpansion
import SixVertexJams.AFMeanRejectionLimits

/-!
# Straddling-probe bounds along an arctic tangent

The finite estimate in §5.1 is expressed using the exact phase increment
before the choice of the probe parameter.
-/

namespace SixVertexJams.Probe

open Set Spectral
open scoped BigOperators

noncomputable section

/-- The normalization exponent of the mean rejection transform. -/
def arcticRejectionRate (P : Parameters) (u k : ℝ) : ℝ :=
  arcticBoundaryFreeEnergy P (u + k) - arcticBoundaryFreeEnergy P u - k

theorem arctic_meanRejection_small_probe (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ Ioi 0) :
    ∃ kI C : ℝ, 0 < kI ∧ 0 < C ∧ (∀ u ∈ I, kI < u) ∧
      ∀ (n : ℕ) (u k : ℝ), u ∈ I → |k| < kI →
        |Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) *
          meanRejectionTransform P.weights n u k - 1| ≤ C * |k| := by
  by_cases hr : P.regime = .antiferroelectric
  · simpa only [arcticRejectionRate, arcticBoundaryFreeEnergy, if_pos hr, afRejectionRate] using
      af_meanRejection_small_probe P hr I hI hSub
  · simpa only [arcticRejectionRate, arcticBoundaryFreeEnergy, if_neg hr, continuousRejectionRate] using
      continuous_meanRejection_small_probe P hr I hI hSub

/-- The discrete tangent (5.1). The row coordinate starts at the entry cut. -/
def discreteArcticTangent (P : Parameters) (n : ℕ) (u r : ℝ) : ℝ :=
  (n + 1 : ℝ) * curveAbscissaAtTilt P u +
    stepMean P.weights u * (r - (n + 1 : ℝ) * curveHeightAtTilt P u)

/-- The probability that an entry cut crosses a prescribed column profile. -/
def pathTailProbability {n : ℕ} (W : Weights) (f : Fin (n + 1) → ℝ) : ℝ := by
  classical
  exact ∑ σ : Configuration (n + 1),
    if ∃ j : Fin (n + 1), f j ≤ (exitPosition σ j : ℝ) then σ.probability W else 0

theorem pathTailProbability_le_one {n : ℕ} (W : Weights) (f : Fin (n + 1) → ℝ) :
    pathTailProbability W f ≤ 1 := by
  classical
  rw [pathTailProbability, ← Configuration.sum_probability (N := n + 1) W]
  apply Finset.sum_le_sum
  intro σ _
  split_ifs
  · exact le_rfl
  · exact (σ.probability_pos W).le

theorem pathTail_le_meanRejection {n : ℕ} (W : Weights) (hW : W.admissible)
    {lam k z : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) (f : Fin (n + 1) → ℝ)
    (hz : ∀ j, z ≤ -k - k * (n + 1 : ℝ) + k * f j +
      (j.val : ℝ) * stepLogTransform W lam k) :
    pathTailProbability W f ≤ Real.exp (-z) * meanRejectionTransform W n lam k := by
  classical
  have hBound : Real.exp z * pathTailProbability W f ≤ meanRejectionTransform W n lam k := by
    unfold pathTailProbability meanRejectionTransform
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      rw [mul_comm (Real.exp z)]
      apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
      apply le_trans (Real.exp_le_exp.mpr _) (expRejectionTransform_ge_row σ W hW hlam hk j)
      exact (hz j).trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hj hk) _) _)
    · rw [mul_zero]
      exact mul_nonneg (σ.probability_pos W).le (expRejectionTransform_nonneg σ W hW hlam k)
  rw [Real.exp_neg, ← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.exp_pos z)).mpr (by simpa only [mul_comm] using hBound)

/-- The exact identity (5.2) before the Taylor expansion. -/
theorem arcticPhase_straddle_eq (P : Parameters) (u t : ℝ) :
    arcticPhase P u (u + t) - arcticPhase P u (u - t) =
      arcticRejectionRate P (u - t) (2 * t) + 2 * t -
      2 * t * curveAbscissaAtTilt P u -
      curveHeightAtTilt P u * stepLogTransform P.weights (u - t) (2 * t) := by
  have he : u - t + 2 * t = u + t := by ring
  simp only [arcticPhase, phase, arcticRejectionRate, stepLogTransform, he, rowFreeEnergy_eq_rowEnergy]
  ring

private theorem absorb_straddle_prefactor {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 + 2 * C * t) * Real.exp (2 * t) ≤ 1 + (4 + 6 * C) * t := by
  have hExp : Real.exp (2 * t) ≤ 1 + 4 * t := by
    have h := Real.abs_exp_sub_one_le (show |2 * t| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ 2 * t by positivity)] at h
    linarith [le_abs_self (Real.exp (2 * t) - 1)]
  apply (mul_le_mul_of_nonneg_left hExp (by positivity)).trans
  nlinarith [mul_nonneg hC (mul_nonneg ht (sub_nonneg.mpr ht'))]

/-- The one-row estimate of §5.1 with the phase retained exactly. -/
theorem upperTail_le_straddlingPhase (P : Parameters) {n : ℕ} {u t C d : ℝ}
    (hu : 0 < u - t) (ht : 0 < t) (ht' : t ≤ 1 / 2) (hC : 0 ≤ C)
    (hMean : Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P (u - t) (2 * t)) *
        meanRejectionTransform P.weights n (u - t) (2 * t) ≤ 1 + 2 * C * t)
    (j : Fin (n + 1)) (hj : (j.val : ℝ) ≤ (n + 1 : ℝ) * curveHeightAtTilt P u) :
    upperTailProbability P.weights j ((n + 1 : ℝ) * curveAbscissaAtTilt P u + d) ≤
      (1 + (4 + 6 * C) * t) * Real.exp ((n + 1 : ℝ) *
        (arcticPhase P u (u + t) - arcticPhase P u (u - t)) - 2 * t * d) := by
  let N : ℝ := n + 1
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let k := 2 * t
  let ψ := stepLogTransform P.weights (u - t) k
  let R := arcticRejectionRate P (u - t) k
  let D := arcticPhase P u (u + t) - arcticPhase P u (u - t)
  have hψ : ψ < 0 := by
    unfold ψ stepLogTransform
    rw [rowFreeEnergy_eq_rowEnergy]
    exact sub_neg.mpr (rowEnergy_strictAntiOn
      (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2) hu
      (show 0 < u - t + k from add_pos hu (mul_pos (by norm_num) ht))
      (lt_add_of_pos_right (u - t) (mul_pos (by norm_num : (0 : ℝ) < 2) ht)))
  have hD : D = R + k - k * x - y * ψ := arcticPhase_straddle_eq P u t
  have hBound := upperTail_le_meanRejection P.weights P.weights_admissible hu
    (show 0 ≤ k by dsimp [k]; positivity) j (N * x + d)
  change upperTailProbability P.weights j (N * x + d) ≤
    Real.exp (k + k * (N - (N * x + d)) - (j.val : ℝ) * ψ) *
      meanRejectionTransform P.weights n (u - t) k at hBound
  have hEx : k + k * (N - (N * x + d)) - (j.val : ℝ) * ψ ≤ k + (N * D - k * d) - N * R := by
    rw [hD]
    have hj' : (j.val : ℝ) ≤ N * y := hj
    linarith only [show k + k * (N - (N * x + d)) - (j.val : ℝ) * ψ =
      k + (N * (R + k - k * x - y * ψ) - k * d) - N * R +
        (N * y - (j.val : ℝ)) * ψ by ring,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hj') hψ.le]
  apply hBound.trans
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hEx) _).trans
  · change Real.exp (k + (N * D - k * d) - N * R) *
        meanRejectionTransform P.weights n (u - t) k ≤ _
    rw [show k + (N * D - k * d) - N * R = k + (N * D - k * d) + (-(N : ℝ) * R) by ring,
      Real.exp_add, Real.exp_add, mul_assoc, mul_assoc]
    calc
      _ ≤ Real.exp k * (Real.exp (N * D - k * d) * (1 + 2 * C * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMean (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = (1 + 2 * C * t) * Real.exp (2 * t) * Real.exp (N * D - k * d) := by
        dsimp only [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_straddle_prefactor hC ht.le ht') (Real.exp_nonneg _)
  · have hF (σ : Configuration (n + 1)) : 0 ≤ expRejectionTransform σ P.weights (u - t) k :=
      expRejectionTransform_nonneg σ P.weights P.weights_admissible hu k
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (σ.probability_pos P.weights).le (hF σ)

end

end SixVertexJams.Probe
