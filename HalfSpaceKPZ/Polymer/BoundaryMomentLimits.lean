module

public import HalfSpaceKPZ.Polymer.LogGammaMoments
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary moment estimates for replacing the diagonal weights by their means -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The Robin boundary drift is the scaled difference between one and the mean of `X`. -/
theorem tendsto_latticeBoundaryWeight_mean_correction (α : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (1 -
      ∫ w, latticeBoundaryWeight N w ∂inverseGammaMeasure (latticeTheta N + α)))
      atTop (𝓝 (α - 1 / 2)) := by
  let A := α - 1 / 2
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hstable : Tendsto (fun N : ℕ ↦ A / (1 + A * (Real.sqrt N)⁻¹)) atTop (𝓝 A) := by
    have hd := tendsto_const_nhds (x := (1 : ℝ)) |>.add (tendsto_const_nhds (x := A) |>.mul hinv)
    have hquot := (tendsto_const_nhds (x := A)).div hd (by simp)
    change Tendsto (fun N : ℕ ↦ A / (1 + A * (Real.sqrt N)⁻¹)) atTop (𝓝 (A / (1 + A * 0))) at hquot
    simpa only [mul_zero, add_zero, div_one] using hquot
  refine hstable.congr' ?_
  filter_upwards [hsqrt.eventually (eventually_gt_atTop (|A| + 1))] with N hN
  let s := Real.sqrt N
  have hs : 0 < s := by linarith [abs_nonneg A]
  have hd : 0 < s + A := by linarith [neg_abs_le A]
  have hshape : 1 < latticeTheta N + α := by
    unfold latticeTheta
    change 1 < s + 1 / 2 + α
    unfold A at hd
    linarith
  rw [integral_latticeBoundaryWeight hshape]
  change A / (1 + A * s⁻¹) = s * (1 - s / (s + A))
  have hnorm : 1 + A * s⁻¹ = (s + A) / s := by
    field_simp [hs.ne']
  rw [hnorm]
  field_simp [hs.ne', hd.ne']
  ring

/-- The exact boundary variance is at most `8 / √N` once the boundary shape is large enough. -/
theorem variance_latticeBoundaryWeight_le {N α : ℝ} (hN : 0 < N)
    (hlarge : 2 * (|α - 1 / 2| + 1) ≤ Real.sqrt N) :
    variance (latticeBoundaryWeight N) (inverseGammaMeasure (latticeTheta N + α)) ≤ 8 / Real.sqrt N := by
  let s := Real.sqrt N
  let A := α - 1 / 2
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have h₁ : s / 2 ≤ s + A := by linarith [neg_abs_le A]
  have h₂ : s / 2 ≤ s + A - 1 := by linarith [neg_abs_le A]
  have hshape : 2 < latticeTheta N + α := by
    unfold latticeTheta
    change 2 < s + 1 / 2 + α
    unfold A at h₂
    linarith
  rw [variance_latticeBoundaryWeight hN.le hshape]
  change N / ((s + A) ^ 2 * (s + A - 1)) ≤ 8 / s
  have hden : (s / 2) ^ 3 ≤ (s + A) ^ 2 * (s + A - 1) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
    gcongr
  calc
    _ ≤ N / (s / 2) ^ 3 := div_le_div_of_nonneg_left hN.le (by positivity) hden
    _ = 8 / s := by
      have hsN : s ^ 2 = N := Real.sq_sqrt hN.le
      rw [← hsN]
      field_simp [hs.ne']
      ring

end HalfSpaceKPZ.Polymer
