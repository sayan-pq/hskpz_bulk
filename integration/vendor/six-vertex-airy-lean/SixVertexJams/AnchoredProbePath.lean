import AHPortCompat
import SixVertexJams.ProbeDonsker
import SixVertexJams.ProbeDrift
import SixVertexJams.ContinuumProbe
import SixVertexJams.ProbeBridgeCompletionGeometry

/-!
# Continuous interpolation of the anchored probe

The interpolation is evaluated on the centered arctic time coordinate, with
constant extensions beyond the first and the last walk points.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology BigOperators

noncomputable section

/-- The polygonal cumulative sum on raw walk time. -/
def rawWalkInterpolation {N : ℕ} (z : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ i, z i * clipUnit (s - (i.val : ℝ))

theorem continuous_rawWalkInterpolation {N : ℕ} (z : Fin N → ℝ) :
    Continuous (rawWalkInterpolation z) := by
  unfold rawWalkInterpolation
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  have hArg : Continuous (fun s : ℝ => s - (i.val : ℝ)) := continuous_id.sub continuous_const
  have hClip : Continuous (clipUnit : ℝ → ℝ) := by unfold clipUnit; fun_prop
  exact hClip.comp hArg

theorem rawWalkInterpolation_nat {N : ℕ} (z : Fin N → ℝ) (j : ℕ) :
    rawWalkInterpolation z (j : ℝ) = realPrefix z j := by
  unfold rawWalkInterpolation realPrefix
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have hR : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [clipUnit_of_one_le (by linarith only [hR]), mul_one]
  · have hR : (j : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast le_of_not_gt h
    rw [clipUnit_of_nonpos (sub_nonpos.mpr hR), mul_zero]

theorem rawWalkInterpolation_eq_walkInterpolation {N : ℕ} (z : Fin N → ℝ) (t : UnitTime) :
    rawWalkInterpolation z ((N : ℝ) * (t : ℝ)) = walkInterpolation z t := by
  unfold rawWalkInterpolation walkInterpolation
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rfl

theorem rawWalkInterpolation_centered_nat (W : Weights) {N : ℕ}
    (u : ℝ) (x : Fin N → ℕ) (j : Fin N) :
    rawWalkInterpolation (fun i => (x i : ℝ) - stepMean W u) j.val =
      ((Walk.ofSteps x).displacement j.castSucc : ℝ) - (j.val : ℝ) * stepMean W u := by
  rw [rawWalkInterpolation_nat, realPrefix_centered_eq_chordPrefix _ _ j.isLt.le]
  change centeredPrefix (finiteCenteredSteps W (fun _ => u)
    (fun i (x : Fin N → ℕ) => x i)) j.val x = _
  rw [centeredPrefix_probe_eq, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

/-- The scaled probe path whose value at a lattice time is exactly
`probeScaledIncrement`. The scale `H` is the number of rows per unit time. -/
def anchoredProbePath (W : Weights) {N : ℕ} (u Q H center : ℝ) (a : Fin N)
    (x : Fin N → ℕ) : ContinuousPath :=
  let z (i : Fin N) := (x i : ℝ) - stepMean W u
  ⟨fun t => (rawWalkInterpolation z (center + H * t) - rawWalkInterpolation z a.val) / Q,
    ((((continuous_rawWalkInterpolation z).comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).div_const _)⟩

/-- Exact equality at the manuscript's arctic lattice times. -/
theorem anchoredProbePath_grid (W : Weights) {n : ℕ} {H : ℝ} (hH : H ≠ 0)
    (u Q center : ℝ) (a : Fin (n + 1)) (x : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    anchoredProbePath W u Q H center a x (((j.val : ℝ) - center) / H) =
      probeScaledIncrement W u Q a x j := by
  change ((rawWalkInterpolation (fun i => (x i : ℝ) - stepMean W u)
      (center + H * (((j.val : ℝ) - center) / H)) -
    rawWalkInterpolation (fun i => (x i : ℝ) - stepMean W u) a.val) / Q) = _
  rw [show center + H * (((j.val : ℝ) - center) / H) = (j.val : ℝ) by field_simp; ring,
    rawWalkInterpolation_centered_nat W u x j, rawWalkInterpolation_centered_nat W u x a,
    probeScaledIncrement]
  congr 1
  ring

/-- Exact inhomogeneous path measure used by the anchored transform. -/
def anchoredProbePathLaw (W : Weights) {N : ℕ} (u k Q H center : ℝ)
    (a : Fin N) (hu : 0 < u) (huk : 0 < u + k) : ProbabilityMeasure ContinuousPath :=
  ⟨(inhomogeneousProbeMeasure W (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)).map
      (anchoredProbePath W u Q H center a),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Join two unit paths, taking the first as the reversed left path. -/
def glueUnitProbePath (S : ℝ) (p : UnitPath × UnitPath) : ContinuousPath :=
  ⟨fun t => p.2 (clippedTime (t / S)) - p.1 (clippedTime (-t / S)),
    (p.2.continuous.comp (continuous_clippedTime.comp (continuous_id.div_const _))).sub
      (p.1.continuous.comp (continuous_clippedTime.comp (continuous_id.neg.div_const _)))⟩

theorem continuous_glueUnitProbePath (S : ℝ) : Continuous (glueUnitProbePath S) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (UnitPath × UnitPath) × ℝ =>
    z.1.2 (clippedTime (z.2 / S)) - z.1.1 (clippedTime (-z.2 / S))
  exact (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_clippedTime.comp (continuous_snd.div_const _)))).sub
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_clippedTime.comp (continuous_snd.neg.div_const _))))

end

end SixVertexJams.Probe
