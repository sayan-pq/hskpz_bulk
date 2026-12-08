import SixVertexJams.TangentProbeBounds

/-!
# The straddling probe and the maximum over row cuts
-/

namespace SixVertexJams.Probe

open Spectral
open scoped BigOperators

noncomputable section

theorem pathTailProbability_eq_zero_of_above_width {n : ℕ} (W : Weights)
    {f : Fin (n + 1) → ℝ} (hf : ∀ j, (n + 1 : ℝ) < f j) :
    pathTailProbability W f = 0 := by
  classical
  unfold pathTailProbability
  apply Finset.sum_eq_zero
  intro σ _
  rw [if_neg]
  rintro ⟨j, hj⟩
  have h : (exitPosition σ j : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (exitPosition_bounds σ j).2
  exact (hf j).not_ge (hj.trans h)

theorem pathTail_le_straddlingPhase (P : Parameters) {n : ℕ} {u t C d : ℝ}
    (hu : 0 < u - t) (ht : 0 < t)
    (hMean : Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P (u - t) (2 * t)) *
        meanRejectionTransform P.weights n (u - t) (2 * t) ≤ 1 + 2 * C * t) :
    pathTailProbability P.weights (fun j : Fin (n + 1) => discreteArcticTangent P n u j.val + d) ≤
      (1 + 2 * C * t) * Real.exp (2 * t + (n + 1 : ℝ) *
        (arcticPhase P u (u + t) - arcticPhase P u (u - t) +
          |stepLogTransform P.weights (u - t) (2 * t) + 2 * t * stepMean P.weights u|) - 2 * t * d) := by
  let N : ℝ := n + 1
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let v := stepMean P.weights u
  let k := 2 * t
  let ψ := stepLogTransform P.weights (u - t) k
  let R := arcticRejectionRate P (u - t) k
  let D := arcticPhase P u (u + t) - arcticPhase P u (u - t)
  let E := k + N * (D + |ψ + k * v|) - k * d
  have hu' : 0 < u := by linarith
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    have h := curveAtTilt_ranges P hu'
    exact ⟨h.1.le, (h.2.1.trans h.2.2).le⟩
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hny : 0 ≤ N * y := mul_nonneg hN hy.1
  have hnY : N * y ≤ N := mul_le_of_le_one_right hN hy.2
  have hD : D = R + k - k * x - y * ψ := arcticPhase_straddle_eq P u t
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hz (j : Fin (n + 1)) : N * R - E ≤ -k - k * N +
      k * (discreteArcticTangent P n u j.val + d) + (j.val : ℝ) * ψ := by
    have hj : (j.val : ℝ) ≤ N := by dsimp [N]; exact_mod_cast j.isLt.le
    have hj₀ : (0 : ℝ) ≤ j.val := by positivity
    have hA : |(j.val : ℝ) - N * y| ≤ N := abs_le.mpr ⟨by linarith, by linarith⟩
    have hC : -N * |ψ + k * v| ≤ ((j.val : ℝ) - N * y) * (ψ + k * v) := by
      have h := mul_le_mul_of_nonneg_right hA (abs_nonneg (ψ + k * v))
      rw [← abs_mul] at h
      simpa only [neg_mul] using (neg_le_neg h).trans (neg_abs_le _)
    dsimp only [E]
    rw [hD]
    change N * R - (k + N * (R + k - k * x - y * ψ + |ψ + k * v|) - k * d) ≤
      -k - k * N + k * (N * x + v * ((j.val : ℝ) - N * y) + d) + (j.val : ℝ) * ψ
    linear_combination hC
  apply (pathTail_le_meanRejection P.weights P.weights_admissible hu hk _ hz).trans
  change Real.exp (-(N * R - E)) * meanRejectionTransform P.weights n (u - t) k ≤
    (1 + 2 * C * t) * Real.exp E
  rw [show -(N * R - E) = E + -N * R by ring, Real.exp_add, mul_assoc, mul_comm (1 + 2 * C * t)]
  exact mul_le_mul_of_nonneg_left hMean (Real.exp_nonneg _)

end

end SixVertexJams.Probe
