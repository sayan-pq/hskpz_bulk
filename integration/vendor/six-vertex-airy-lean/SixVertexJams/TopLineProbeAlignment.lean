import SixVertexJams.FiniteProbeWindow
import SixVertexJams.ArcticProbeScales

/-!
# Aligning the probe with the manuscript's top line

Probe cuts use zero-based row indices. The outer path uses the number of
completed rows, so one row shift connects their affine interpolations.
-/

namespace SixVertexJams.Probe

open Set Spectral WindowLowerTail

noncomputable section

theorem exitInterpolation_eq_outerInterpolation_add_one {n : ℕ}
    (σ : Configuration (n + 1)) {s : ℝ} (hs : 0 ≤ s) (hn : s < n) :
    exitInterpolation σ s = outerInterpolation σ (s + 1) := by
  let j := ⌊s⌋₊
  let θ := s - (j : ℝ)
  have hj : j < n := by exact_mod_cast (Nat.floor_le hs).trans_lt hn
  have hθ : θ ∈ Icc 0 1 := bracket_weight hs
  have he : (j : ℝ) + θ = s := by dsimp [θ]; ring
  rw [← he, exitInterpolation_between σ j hθ, exitInterpolation_nat σ hj.le,
    exitInterpolation_nat σ (Nat.succ_le_of_lt hj), he, outerInterpolation, Nat.floor_add_one hs]
  change (1 - θ) * (outerPosition σ (j + 1) : ℝ) + θ * (outerPosition σ (j + 1 + 1) : ℝ) =
    (1 - (s + 1 - ((j + 1 : ℕ) : ℝ))) * (outerPosition σ (j + 1) : ℝ) +
      (s + 1 - ((j + 1 : ℕ) : ℝ)) * (outerPosition σ (j + 1 + 1) : ℝ)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, θ]

/-- The difference between the two line normalizations is exactly the row
shift and its corresponding tangent displacement. -/
theorem probeHeightPath_eq_topScaledLine_add (P : Parameters) {n : ℕ}
    (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) {t : ℝ}
    (ht₀ : 0 ≤ probeRowCenter P n u + probeTimeScale P n u * t)
    (ht₁ : probeRowCenter P n u + probeTimeScale P n u * t < n) :
    probeHeightPath P σ u (probeVerticalScale P n u) (probeTimeScale P n u)
      (probeRowCenter P n u) t =
      topScaledLine P σ u (t + (probeTimeScale P n u)⁻¹) +
        stepMean P.weights u / probeVerticalScale P n u := by
  let H := probeTimeScale P n u
  let Q := probeVerticalScale P n u
  let c := probeRowCenter P n u
  let v := stepMean P.weights u
  have hH : H ≠ 0 := (probeTimeScale_pos P n hu).ne'
  have he : H * (t + H⁻¹) = H * t + 1 := by
    rw [mul_add, mul_inv_cancel₀ hH]
  change (exitInterpolation σ (c + H * t) - discreteArcticTangent P n u (c + H * t)) / Q = _
  rw [exitInterpolation_eq_outerInterpolation_add_one σ ht₀ ht₁]
  have hQ : Q = arcticPhaseScale P u * (n + 1 : ℝ) ^ (1 / 3 : ℝ) := by
    simp only [Q, probeVerticalScale, Nat.cast_add, Nat.cast_one]
  have hTime : H = arcticTimeScale P u * ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    have hN : 0 ≤ (n + 1 : ℝ) := by positivity
    simp only [H, probeTimeScale, Nat.cast_add, Nat.cast_one]
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast hN]
  have hCenter : c = (n + 1 : ℝ) * curveHeightAtTilt P u := by
    simp only [c, probeRowCenter, Nat.cast_add, Nat.cast_one]
  unfold topScaledLine
  dsimp only
  rw [← hQ, ← hTime]
  have ht : c + H * t + 1 = (n + 1 : ℝ) * curveHeightAtTilt P u + H * (t + H⁻¹) := by
    rw [he, ← hCenter]
    ring
  rw [ht, mul_assoc (stepMean P.weights u) (arcticTimeScale P u), ← hTime]
  change (outerInterpolation σ ((n + 1 : ℝ) * curveHeightAtTilt P u + H * (t + H⁻¹)) -
    discreteArcticTangent P n u (c + H * t)) / Q =
    (outerInterpolation σ ((n + 1 : ℝ) * curveHeightAtTilt P u + H * (t + H⁻¹)) -
      (n + 1 : ℝ) * curveAbscissaAtTilt P u - v * H * (t + H⁻¹)) / Q + v / Q
  rw [← add_div]
  congr 1
  unfold discreteArcticTangent
  rw [← hCenter, mul_assoc v H, he]
  ring

end

end SixVertexJams.Probe
