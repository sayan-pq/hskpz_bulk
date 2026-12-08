import AHPortCompat
import SixVertexJams.ProbeBridgeDensity
import SixVertexJams.ProbeBlockCLT
import SixVertexJams.BrownianContinuous

/-!
# Continuous interpolation of centered probe walks
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology BigOperators

noncomputable section

/-- The continuous weight of increment (i) in the interpolation with (n) steps. -/
def walkInterpolationWeight (n : ℕ) (i : Fin n) : UnitPath :=
  ⟨fun t => clipUnit ((n : ℝ) * (t : ℝ) - (i.val : ℝ)), by
    unfold clipUnit
    exact continuous_const.min (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩

/-- The continuous interpolation of a cumulative sum, starting at zero. -/
def walkInterpolation {n : ℕ} (z : Fin n → ℝ) : UnitPath :=
  ∑ i, z i • walkInterpolationWeight n i

theorem continuous_walkInterpolation (n : ℕ) : Continuous (walkInterpolation (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

/-- Unscaled real sum over the first (r) coordinates. -/
def realPrefix {n : ℕ} (z : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < r then z i else 0

theorem realPrefix_zero {n : ℕ} (z : Fin n → ℝ) : realPrefix z 0 = 0 := by simp [realPrefix]

theorem realPrefix_succ {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    realPrefix z (i.val + 1) = realPrefix z i.val + z i := by
  unfold realPrefix
  have he (j : Fin n) : (if j.val < i.val + 1 then z j else 0) =
      (if j.val < i.val then z j else 0) + (if j = i then z i else 0) := by
    by_cases h : j = i
    · subst j
      simp
    have h' : j.val ≠ i.val := fun h'' => h (Fin.ext h'')
    by_cases hj : j.val < i.val
    · simp [hj, h, Nat.lt_succ_of_lt hj]
    · have h'' : ¬ j.val < i.val + 1 := by omega
      simp [hj, h, h'']
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- On one mesh interval the path is the affine interpolation of neighboring sums. -/
theorem walkInterpolation_apply_cell {n : ℕ} (z : Fin n → ℝ) (t : UnitTime) (i : Fin n)
    (hl : (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ)) (hr : (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    walkInterpolation z t = realPrefix z i.val + ((n : ℝ) * (t : ℝ) - (i.val : ℝ)) * z i := by
  unfold walkInterpolation realPrefix
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  let θ := (n : ℝ) * (t : ℝ) - (i.val : ℝ)
  have hZ (j : Fin n) : z j * walkInterpolationWeight n j t =
      (if j.val < i.val then z j else 0) + (if j = i then θ * z i else 0) := by
    change z j * clipUnit ((n : ℝ) * (t : ℝ) - (j.val : ℝ)) = _
    by_cases he : j = i
    · subst j
      rw [clipUnit_of_unit (sub_nonneg.mpr hl) (by linarith only [hr])]
      simp [θ, mul_comm]
    have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    by_cases h : j.val < i.val
    · have hc : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [clipUnit_of_one_le (by linarith only [hl, hc])]
      simp [h, he]
    · have hN : i.val + 1 ≤ j.val := by omega
      have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hN
      rw [clipUnit_of_nonpos (by linarith only [hr, hc])]
      simp [h, he]
  simp_rw [hZ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem walkInterpolation_apply_cell_convex {n : ℕ} (z : Fin n → ℝ) (t : UnitTime) (i : Fin n)
    (hl : (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ)) (hr : (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    let θ := (n : ℝ) * (t : ℝ) - (i.val : ℝ)
    walkInterpolation z t = (1 - θ) * realPrefix z i.val + θ * realPrefix z (i.val + 1) := by
  rw [walkInterpolation_apply_cell z t i hl hr, realPrefix_succ]
  ring

theorem exists_walkInterpolation_cell {n : ℕ} (hn : 0 < n) (t : UnitTime) :
    ∃ i : Fin n, (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ) ∧ (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1 := by
  let u := (n : ℝ) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hu1 : u ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  let k := ⌊u⌋₊
  have hk : (k : ℝ) ≤ u := Nat.floor_le hu0
  by_cases h : k < n
  · exact ⟨⟨k, h⟩, hk, (Nat.lt_floor_add_one u).le⟩
  · have hNK : n ≤ k := le_of_not_gt h
    have hU : u = (n : ℝ) := le_antisymm hu1 ((by exact_mod_cast hNK : (n : ℝ) ≤ k).trans hk)
    refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
    · change ((n - 1 : ℕ) : ℝ) ≤ u
      rw [hU]
      exact_mod_cast Nat.sub_le n 1
    · change u ≤ ((n - 1 : ℕ) : ℝ) + 1
      rw [hU]
      exact_mod_cast (Nat.sub_add_cancel hn).ge

/-- The interpolation of the actual centered increments, in unit variance scaling. -/
def scaledProbePath (W : Weights) (lam : ℝ) {n : ℕ} (x : Fin n → ℕ) : UnitPath :=
  (probeBlockScale W lam n)⁻¹ • walkInterpolation (fun i => (x i : ℝ) - stepMean W lam)

theorem measurable_scaledProbePath (W : Weights) (lam : ℝ) (n : ℕ) :
    Measurable (scaledProbePath W lam (n := n)) := measurable_of_countable _

def scaledProbePathLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ProbabilityMeasure UnitPath :=
  ⟨(probeProductMeasure W hlam n).map (scaledProbePath W lam),
    Measure.isProbabilityMeasure_map (measurable_scaledProbePath W lam n).aemeasurable⟩

theorem realPrefix_centered_eq_chordPrefix {n : ℕ} (v : ℝ) (x : Fin n → ℕ) {r : ℕ} (hr : r ≤ n) :
    realPrefix (fun i => (x i : ℝ) - v) r = chordPrefix v x r := by
  unfold realPrefix chordPrefix centeredPrefix
  let f (i : ℕ) := zeroPadded (fun j (y : Fin n → ℕ) => (y j : ℝ) - v) i x
  have he (i : Fin n) : (if i.val < r then (x i : ℝ) - v else 0) =
      (fun j : ℕ => if j < r then f j else 0) i.val := by
    dsimp only [f, zeroPadded]
    rw [dif_pos i.isLt]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < r then f j else 0) n]
  rw [← Finset.sum_filter, show Finset.filter (fun i => i < r) (Finset.range n) = Finset.range r by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨And.right, fun hi => ⟨hi.trans_le hr, hi⟩⟩]

end

end SixVertexJams.Probe
