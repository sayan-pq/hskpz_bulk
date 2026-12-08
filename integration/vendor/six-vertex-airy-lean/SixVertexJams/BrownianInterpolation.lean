import SixVertexJams.DyadicBrownianLaw
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interpolated Gaussian paths and their covariance

The difference between successive interpolated paths is a sum of
disjoint tents with Gaussian heights. Their covariance converges
uniformly to the minimum of the two times.
-/

namespace SixVertexJams.Brownian

open Set Filter
open scoped Topology

noncomputable section

abbrev UnitTime := Icc (0 : ℝ) 1

instance unitTimeCompact : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc

abbrev UnitPath := C(UnitTime, ℝ)

def interpolationWeight (n : ℕ) (j : Fin (2 ^ n)) (t : UnitTime) : ℝ :=
  clipUnit ((2 : ℝ) ^ n * (t : ℝ) - (j : ℕ))

def interpolationWeightContinuous (n : ℕ) (j : Fin (2 ^ n)) : UnitPath :=
  ⟨interpolationWeight n j, by
    unfold interpolationWeight clipUnit
    exact continuous_const.min (continuous_const.max ((continuous_const.mul
      continuous_subtype_val).sub continuous_const))⟩

def brownianApprox (n : ℕ) (ω : NoiseSpace) : UnitPath :=
  ∑ j, dyadicIncrement n j ω • interpolationWeightContinuous n j

theorem brownianApprox_apply (n : ℕ) (ω : NoiseSpace) (t : UnitTime) :
    brownianApprox n ω t = incrementCombination n (fun j => interpolationWeight n j t) ω := by
  simp only [brownianApprox, incrementCombination, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  exact fun j _ => mul_comm _ _

private theorem interpolationWeight_child (n : ℕ) (j : Fin (2 ^ n)) (a : Fin 2) (t : UnitTime) :
    interpolationWeight (n + 1) (dyadicChildren n (j, a)) t =
      clipUnit (2 * ((2 : ℝ) ^ n * (t : ℝ) - (j : ℕ)) - (a : ℕ)) := by
  unfold interpolationWeight
  rw [dyadicChildren_val, pow_succ]
  push_cast
  congr 1
  ring

theorem brownianApprox_succ_sub (n : ℕ) (ω : NoiseSpace) (t : UnitTime) :
    brownianApprox (n + 1) ω t - brownianApprox n ω t =
      ∑ j : Fin (2 ^ n), splitAmplitude n / 2 *
        dyadicTent ((2 : ℝ) ^ n * (t : ℝ) - (j : ℕ)) * ω (freshIndex n j) := by
  rw [brownianApprox_apply, brownianApprox_apply, incrementCombination_succ, Pi.add_apply]
  have hA : childAverage n (fun j => interpolationWeight (n + 1) j t) = fun j => interpolationWeight n j t := by
    funext j
    rw [childAverage, interpolationWeight_child, interpolationWeight_child]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero]
    rw [clipUnit_children_sum, interpolationWeight]
    ring
  rw [hA, add_sub_cancel_left, freshCombination]
  apply Finset.sum_congr rfl
  intro j _
  rw [childDifference, interpolationWeight_child, interpolationWeight_child]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, dyadicTent]
  ring

theorem norm_brownianApprox_succ_sub_le (n : ℕ) (ω : NoiseSpace) {M : ℝ} (hM : 0 ≤ M)
    (hω : ∀ j : Fin (2 ^ n), |ω (freshIndex n j)| ≤ M) :
    ‖brownianApprox (n + 1) ω - brownianApprox n ω‖ ≤ splitAmplitude n / 2 * M := by
  have hA : 0 ≤ splitAmplitude n / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  apply (ContinuousMap.norm_le _ (mul_nonneg hA hM)).2
  intro t
  rw [ContinuousMap.sub_apply, brownianApprox_succ_sub, Real.norm_eq_abs]
  let x := (2 : ℝ) ^ n * (t : ℝ)
  calc
    _ ≤ ∑ j : Fin (2 ^ n), |splitAmplitude n / 2 * dyadicTent (x - (j : ℕ)) * ω (freshIndex n j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (2 ^ n), (splitAmplitude n / 2 * M) * dyadicTent (x - (j : ℕ)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (dyadicTent_nonneg _)]
      calc
        _ ≤ splitAmplitude n / 2 * dyadicTent (x - (j : ℕ)) * M :=
          mul_le_mul_of_nonneg_left (hω j) (mul_nonneg hA (dyadicTent_nonneg _))
        _ = _ := by ring
    _ ≤ splitAmplitude n / 2 * M := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hA hM) (sum_dyadicTent_le_one _ _)

def brownianApproxCov (n : ℕ) (s t : UnitTime) : ℝ :=
  dyadicVariance n * ∑ j : Fin (2 ^ n), interpolationWeight n j s * interpolationWeight n j t

theorem abs_brownianApproxCov_sub_min_le (n : ℕ) (s t : UnitTime) :
    |brownianApproxCov n s t - min (s : ℝ) (t : ℝ)| ≤ dyadicVariance n := by
  wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
  · have ht := this t s (le_of_not_ge hst)
    simpa only [brownianApproxCov, mul_comm (interpolationWeight n _ t), min_comm (t : ℝ)] using ht
  let M : ℝ := (2 : ℝ) ^ n
  have hMc : ((2 ^ n : ℕ) : ℝ) = M := by push_cast; rfl
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h := clipUnit_covariance_mesh (m := 2 ^ n) (s := M * (s : ℝ)) (t := M * (t : ℝ))
    (mul_nonneg hM s.property.1) (mul_le_mul_of_nonneg_left hst hM)
    (by rw [hMc]; exact mul_le_of_le_one_right hM t.property.2)
  have hMd : dyadicVariance n * M = 1 := by
    dsimp [dyadicVariance, M]
    rw [← mul_pow]
    norm_num
  have he : (s : ℝ) - brownianApproxCov n s t =
      dyadicVariance n * (M * (s : ℝ) -
        ∑ j : Fin (2 ^ n), interpolationWeight n j s * interpolationWeight n j t) := by
    unfold brownianApproxCov
    rw [mul_sub, ← mul_assoc, hMd, one_mul]
  change 0 ≤ M * (s : ℝ) - ∑ j : Fin (2 ^ n), interpolationWeight n j s * interpolationWeight n j t ∧
    M * (s : ℝ) - ∑ j : Fin (2 ^ n), interpolationWeight n j s * interpolationWeight n j t ≤ 1 at h
  rw [min_eq_left hst, abs_sub_comm, he,
    abs_of_nonneg (mul_nonneg (dyadicVariance_nonneg _) h.1)]
  exact mul_le_of_le_one_right (dyadicVariance_nonneg _) h.2

theorem tendsto_brownianApproxCov (s t : UnitTime) :
    Tendsto (fun n => brownianApproxCov n s t) atTop (𝓝 (min (s : ℝ) (t : ℝ))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact abs_brownianApproxCov_sub_min_le n s t)
    (show Tendsto dyadicVariance atTop (𝓝 0) from
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))

end

end SixVertexJams.Brownian
