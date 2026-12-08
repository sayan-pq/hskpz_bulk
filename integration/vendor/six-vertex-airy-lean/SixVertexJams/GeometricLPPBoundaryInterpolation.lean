import SixVertexJams.GeometricLPPExitScores

/-!
# The boundary interpolation at the exit times
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Brownian Probe
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem clippedTime_zero : clippedTime 0 = unitTimeZero := by
  apply Subtype.ext
  change clipUnit 0 = 0
  exact clipUnit_of_nonpos le_rfl

private theorem walkInterpolation_at_zero {m : ℕ} (z : Fin m → ℝ) :
    walkInterpolation z unitTimeZero = 0 := by
  simp only [walkInterpolation, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  change z i * clipUnit ((m : ℝ) * 0 - (i.val : ℝ)) = 0
  rw [clipUnit_of_nonpos (by simp), mul_zero]

private theorem walkInterpolation_at_boundary_node {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (z : Fin m → ℝ) :
    walkInterpolation z (clippedTime ((k : ℝ) / (m : ℝ))) = realPrefix z k := by
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : clipUnit ((k : ℝ) / (m : ℝ)) = (k : ℝ) / (m : ℝ) :=
    clipUnit_of_unit (by positivity) ((div_le_one hM).mpr (by exact_mod_cast hk))
  have hsc : (m : ℝ) * clipUnit ((k : ℝ) / (m : ℝ)) = k := by
    rw [ht, mul_div_cancel₀ _ hM.ne']
  simp only [walkInterpolation, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, realPrefix]
  apply Finset.sum_congr rfl
  intro i _
  change z i * clipUnit ((m : ℝ) * clipUnit ((k : ℝ)/(m : ℝ)) - i.val) = _
  rw [hsc]
  by_cases hi : i.val < k
  · have hc : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have h : 1 ≤ (k : ℝ) - i.val := by linarith
    rw [clipUnit_of_one_le h, mul_one, if_pos hi]
  · have h : (k : ℝ) - i.val ≤ 0 := sub_nonpos.mpr (by exact_mod_cast Nat.le_of_not_gt hi)
    rw [clipUnit_of_nonpos h, mul_zero, if_neg hi]

private theorem realPrefix_eq_gridBoundary {m k : ℕ} (x : Fin m → ℕ) (μ : ℝ)
    (hk : k ≤ m) :
    realPrefix (fun i => (x i : ℝ) - μ) k = (gridBoundary x k : ℝ) - μ * k := by
  induction k with
  | zero => simp [realPrefix_zero]
  | succ k ih =>
    let i : Fin m := ⟨k, by omega⟩
    have he : realPrefix (fun i => (x i : ℝ) - μ) (k+1) =
        realPrefix (fun i => (x i : ℝ) - μ) k + ((x i : ℝ) - μ) :=
      realPrefix_succ _ i
    rw [he, ih (by omega), gridBoundary_step, Nat.cast_add, finiteIncrement_apply x i, Nat.cast_succ]
    ring

def centeredBoundaryInterpolation (m : ℕ) (H Q μ lamL lamR : ℝ)
    (x y : Fin m → ℕ) : ContinuousPath :=
  scaledGlueUnitProbePath ((m : ℝ) / H)
    (-(probeBlockScale geometricWalkWeights lamL m / Q))
    (probeBlockScale geometricWalkWeights lamR m / Q)
    0 ((stepMean geometricWalkWeights lamL - μ) * H / Q)
    (scaledProbePath geometricWalkWeights lamL x, scaledProbePath geometricWalkWeights lamR y) +
  rightBoundaryDrift ((stepMean geometricWalkWeights lamR - μ) * H / Q)

theorem centeredBoundaryInterpolation_eq_grid_left {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    {H Q lamL lamR : ℝ} (hH : 0 < H) (hlamL : 0 < lamL)
    (μ : ℝ) (x y : Fin m → ℕ) :
    centeredBoundaryInterpolation m H Q μ lamL lamR x y (-((k : ℝ)/H)) =
      ((gridBoundary x k : ℝ) - μ * k) / Q := by
  let t : ℝ := (k : ℝ) / H
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < (m : ℝ) / H := div_pos hM hH
  have hZero : clippedTime (-t / ((m : ℝ) / H)) = unitTimeZero := by
    apply Subtype.ext
    change clipUnit (-t / ((m : ℝ)/H)) = 0
    exact clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs.le)
  have hNode : t / ((m : ℝ) / H) = (k : ℝ) / (m : ℝ) := by
    dsimp only [t]
    field_simp
  have hVar : probeBlockScale geometricWalkWeights lamL m ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (by
      rw [rowVariance_eq_geometricBoundaryVariance geometricWalkWeights rfl hlamL]
      exact geometricBoundaryVariance_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlamL))))
      (Real.sqrt_pos.mpr (by exact_mod_cast hm))).ne' 
  change probeBlockScale geometricWalkWeights lamR m / Q *
      scaledProbePath geometricWalkWeights lamR y (clippedTime ((-t+0)/((m : ℝ)/H))) -
      (-(probeBlockScale geometricWalkWeights lamL m/Q)) *
      scaledProbePath geometricWalkWeights lamL x (clippedTime (-(-t+0)/((m : ℝ)/H))) +
      (stepMean geometricWalkWeights lamL - μ)*H/Q * max (-(-t+0)) 0 +
      (stepMean geometricWalkWeights lamR - μ)*H/Q * max (-t) 0 = _
  simp only [add_zero, neg_neg, hZero, hNode, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht),
    scaledProbePath, ContinuousMap.smul_apply, smul_eq_mul, walkInterpolation_at_zero, mul_zero, zero_sub]
  rw [walkInterpolation_at_boundary_node hm hk, realPrefix_eq_gridBoundary x _ hk]
  dsimp only [t]
  have hCancel : H * ((k : ℝ) / H) = k := mul_div_cancel₀ _ hH.ne'
  field_simp [hH.ne', hVar]
  <;> ring

theorem centeredBoundaryInterpolation_eq_grid_right {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    {H Q lamL lamR : ℝ} (hH : 0 < H) (hlamR : 0 < lamR)
    (μ : ℝ) (x y : Fin m → ℕ) :
    centeredBoundaryInterpolation m H Q μ lamL lamR x y ((k : ℝ)/H) =
      ((gridBoundary y k : ℝ) - μ * k) / Q := by
  let t : ℝ := (k : ℝ) / H
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < (m : ℝ) / H := div_pos hM hH
  have hZero : clippedTime (-t / ((m : ℝ) / H)) = unitTimeZero := by
    apply Subtype.ext
    change clipUnit (-t / ((m : ℝ)/H)) = 0
    exact clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs.le)
  have hNode : t / ((m : ℝ) / H) = (k : ℝ) / (m : ℝ) := by
    dsimp only [t]
    field_simp
  have hVar : probeBlockScale geometricWalkWeights lamR m ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (by
      rw [rowVariance_eq_geometricBoundaryVariance geometricWalkWeights rfl hlamR]
      exact geometricBoundaryVariance_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlamR))))
      (Real.sqrt_pos.mpr (by exact_mod_cast hm))).ne' 
  change probeBlockScale geometricWalkWeights lamR m / Q *
      scaledProbePath geometricWalkWeights lamR y (clippedTime ((t+0)/((m : ℝ)/H))) -
      (-(probeBlockScale geometricWalkWeights lamL m/Q)) *
      scaledProbePath geometricWalkWeights lamL x (clippedTime (-(t+0)/((m : ℝ)/H))) +
      (stepMean geometricWalkWeights lamL - μ)*H/Q * max (-(t+0)) 0 +
      (stepMean geometricWalkWeights lamR - μ)*H/Q * max t 0 = _
  simp only [add_zero, hZero, hNode, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht),
    scaledProbePath, ContinuousMap.smul_apply, smul_eq_mul, walkInterpolation_at_zero, mul_zero, sub_zero]
  rw [walkInterpolation_at_boundary_node hm hk, realPrefix_eq_gridBoundary y _ hk]
  dsimp only [t]
  field_simp [hH.ne', hVar]
  <;> ring

end

end SixVertexJams.GeometricLPP
