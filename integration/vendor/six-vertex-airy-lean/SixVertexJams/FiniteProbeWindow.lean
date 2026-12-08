import SixVertexJams.AnchoredProbePath
import SixVertexJams.TopLinePointTightness

/-!
# The linearly interpolated finite probe window

Both inputs in (6.5) interpolate linearly between the same neighboring cuts.
The discrete maximum is bracketed by continuum maxima on nested windows.
-/

namespace SixVertexJams.Probe

open Set Spectral Brownian WindowLowerTail
open scoped BigOperators

noncomputable section

theorem rawWalkInterpolation_between {N : ℕ} (z : Fin N → ℝ) (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) :
    rawWalkInterpolation z ((j : ℝ) + θ) =
      (1 - θ) * rawWalkInterpolation z j + θ * rawWalkInterpolation z (j + 1 : ℕ) := by
  unfold rawWalkInterpolation
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i.val j with hij | hij | hji
  · have h : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    rw [clipUnit_of_one_le (by linarith [hθ.1]), clipUnit_of_one_le (by linarith),
      clipUnit_of_one_le (by linarith)]
    ring
  · have h : (i.val : ℝ) = (j : ℝ) := by exact_mod_cast hij
    rw [h, show (j : ℝ) + θ - j = θ by ring, sub_self, add_sub_cancel_left,
      clipUnit_of_unit hθ.1 hθ.2, clipUnit_of_nonpos le_rfl, clipUnit_of_one_le le_rfl]
    ring
  · have h : (j : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
    rw [clipUnit_of_nonpos (by linarith [hθ.2]), clipUnit_of_nonpos (by linarith),
      clipUnit_of_nonpos (by linarith)]
    ring

theorem rawWalkInterpolation_differences_nat {n : ℕ} (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    a 0 + rawWalkInterpolation (fun i : Fin n => a (i.val + 1) - a i.val) j = a j := by
  rw [rawWalkInterpolation_nat]
  induction j with
  | zero => simp [realPrefix_zero]
  | succ j ih =>
      rw [realPrefix_succ _ (⟨j, hj⟩ : Fin n), ← add_assoc, ih (Nat.le_of_succ_le hj)]
      dsimp only
      ring

private def outerPositionStep {n : ℕ} (σ : Configuration (n + 1)) (i : Fin n) : ℝ :=
  (outerPosition σ (i.val + 2) : ℝ) - (outerPosition σ (i.val + 1) : ℝ)

/-- The continuous exit column on zero-based row time. -/
def exitInterpolation {n : ℕ} (σ : Configuration (n + 1)) (s : ℝ) : ℝ :=
  (outerPosition σ 1 : ℝ) + rawWalkInterpolation (outerPositionStep σ) s

theorem continuous_exitInterpolation {n : ℕ} (σ : Configuration (n + 1)) :
    Continuous (exitInterpolation σ) :=
  continuous_const.add (continuous_rawWalkInterpolation _)

theorem exitInterpolation_nat {n : ℕ} (σ : Configuration (n + 1)) {j : ℕ} (hj : j ≤ n) :
    exitInterpolation σ j = (outerPosition σ (j + 1) : ℝ) := by
  exact rawWalkInterpolation_differences_nat (fun i => (outerPosition σ (i + 1) : ℝ)) hj

theorem exitInterpolation_between {n : ℕ} (σ : Configuration (n + 1)) (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) :
    exitInterpolation σ ((j : ℝ) + θ) =
      (1 - θ) * exitInterpolation σ j + θ * exitInterpolation σ (j + 1 : ℕ) := by
  unfold exitInterpolation
  rw [rawWalkInterpolation_between _ j hθ]
  ring

def probeGridTime (H center : ℝ) (j : ℕ) : ℝ := ((j : ℝ) - center) / H

/-- The configuration part of the probe written on the rescaled time axis. -/
def probeHeightPath (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (u Q H center : ℝ) : ContinuousPath :=
  ⟨fun t => (exitInterpolation σ (center + H * t) - discreteArcticTangent P n u (center + H * t)) / Q,
    (((continuous_exitInterpolation σ).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (by unfold discreteArcticTangent; fun_prop)).div_const _⟩

theorem probeHeightPath_grid (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (u Q : ℝ) {H : ℝ} (hH : H ≠ 0) (center : ℝ) (j : Fin (n + 1)) :
    probeHeightPath P σ u Q H center (probeGridTime H center j.val) = probeScaledHeight P u Q σ j := by
  change (exitInterpolation σ (center + H * probeGridTime H center j.val) -
    discreteArcticTangent P n u (center + H * probeGridTime H center j.val)) / Q = _
  rw [show center + H * probeGridTime H center j.val = (j.val : ℝ) by
    unfold probeGridTime; field_simp; ring]
  rw [exitInterpolation_nat σ (Nat.le_of_lt_succ j.isLt), outerPosition_eq_exitPosition σ j,
    probeScaledHeight]

theorem probeHeightPath_between (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (u Q : ℝ) {H : ℝ} (hH : H ≠ 0) (center : ℝ) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    probeHeightPath P σ u Q H center (((j : ℝ) + θ - center) / H) =
      (1 - θ) * probeHeightPath P σ u Q H center (probeGridTime H center j) +
        θ * probeHeightPath P σ u Q H center (probeGridTime H center (j + 1)) := by
  simp only [probeHeightPath, ContinuousMap.coe_mk, probeGridTime]
  have he (s : ℝ) : center + H * ((s - center) / H) = s := by field_simp; ring
  simp only [he]
  rw [exitInterpolation_between _ _ hθ]
  unfold discreteArcticTangent
  push_cast
  ring

theorem anchoredProbePath_between (W : Weights) {n : ℕ} (u Q : ℝ) {H : ℝ}
    (hH : H ≠ 0) (center : ℝ) (a : Fin (n + 1)) (x : Fin (n + 1) → ℕ)
    (j : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    anchoredProbePath W u Q H center a x (((j : ℝ) + θ - center) / H) =
      (1 - θ) * anchoredProbePath W u Q H center a x (probeGridTime H center j) +
        θ * anchoredProbePath W u Q H center a x (probeGridTime H center (j + 1)) := by
  simp only [anchoredProbePath, ContinuousMap.coe_mk, probeGridTime]
  have he (s : ℝ) : center + H * ((s - center) / H) = s := by field_simp; ring
  simp only [he]
  rw [rawWalkInterpolation_between _ _ hθ]
  ring

end

end SixVertexJams.Probe
