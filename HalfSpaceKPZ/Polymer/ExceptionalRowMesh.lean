module

public import HalfSpaceKPZ.Polymer.ExceptionalRowWindow
import HalfSpaceKPZ.Polymer.PolymerWindowMesh

/-! # Exact one-column mesh for the exceptional-row partition -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_floor_mul_sqrt_finite_sum {N : ℕ} (hN : 0 < N)
    (M : ℕ) (f : ℕ → ℝ) (hf : ∀ n > M, f n = 0) :
    (∫ x in Ioi (0 : ℝ), f ⌊x * sqrt (N : ℝ)⌋₊) =
      (1 / sqrt (N : ℝ)) * ∑ n ∈ Finset.range (M + 1), f n := by
  have h4 : 0 < 4 * N := by positivity
  have hs : sqrt ((4 * N : ℕ) : ℝ) = 2 * sqrt (N : ℝ) := by
    rw [Nat.cast_mul, sqrt_mul (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ))]
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hscale (x : ℝ) : x * (2 * sqrt (N : ℝ)) / 2 = x * sqrt (N : ℝ) := by ring
  simpa only [hs, hscale, show (2 : ℝ) / (2 * sqrt (N : ℝ)) = 1 / sqrt (N : ℝ)
    by rw [div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]] using
      integral_polymerEvenCell_finite_sum h4 M f hf

/-- The right-hand rectangle partition divided by `√N` is precisely the
integral of the row-prefix weight times the ordinary first-exit bulk kernel.
No parity projection is used in this sum. -/
theorem integral_exceptionalDepartureBulk_eq_scaled_partition {N : ℕ} (hN : 0 < N)
    (n : ℕ) (upper : ℤ) (hu : 0 < upper) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (ω : Environment) :
    (∫ x in Ioi (0 : ℝ), exceptionalRowPrefixWeight N x.toNNReal w *
        exceptionalDepartureBulk N (↑n,upper) x.toNNReal ω) =
      scaledSitePartition (sqrt (N : ℝ)) (replaceRowWeights (bulkWeight ω)
        (fun i ↦ w i.toNat) 0) (0,0) (↑n,upper) / sqrt (N : ℝ) := by
  let s := sqrt (N : ℝ)
  let Z (k : ℕ) := scaledSitePartition s (bulkWeight ω) (↑k,1) (↑n,upper)
  let P (m : ℕ) := ∏ i ∈ Finset.range m, (s * w i)
  let F (m : ℕ) := if m = 0 then 0 else P m * Z (m-1)
  have hs : 0 < s := sqrt_pos.2 (by exact_mod_cast hN)
  have hcut (m : ℕ) (hm : m > n + 1) : F m = 0 := by
    have hnot : ¬ ((↑(m - 1 : ℕ) : ℤ) ≤ ↑n ∧ (1 : ℤ) ≤ upper) := by omega
    have hz : Z (m-1) = 0 := by
      unfold Z scaledSitePartition
      rw [partition_eq_zero_of_not_le (bulkWeight ω) hnot, mul_zero]
    simp [F,hz]
  have he : (fun x ↦ exceptionalRowPrefixWeight N x.toNNReal w *
      exceptionalDepartureBulk N (↑n,upper) x.toNNReal ω) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ F ⌊x * s⌋₊ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hval : (x.toNNReal : ℝ) = x := coe_toNNReal _ hx.le
    have hP : exceptionalRowPrefixWeight N x.toNNReal w = P ⌊x * s⌋₊ := by
      unfold exceptionalRowPrefixWeight exceptionalRowLogPrefix P
      rw [hval, exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ exp_log (mul_pos hs (hw i))
    rw [hP]
    unfold exceptionalDepartureBulk exceptionalDepartureSite F Z
    rw [hval]
    split_ifs
    · exact mul_zero _
    · rfl
  rw [integral_congr_ae he, integral_floor_mul_sqrt_finite_sum hN (n+1) F hcut]
  have hsum : ∑ m ∈ Finset.range (n + 1 + 1), F m =
      ∑ k ∈ Finset.range (n + 1), P (k+1) * Z k := by
    rw [Finset.sum_range_succ']
    simp [F]
  have hpart := scaledSitePartition_replaceRowWeights_eq_sum s (bulkWeight ω)
    (fun i ↦ w i.toNat) 0 0 upper hu n
  simp only [zero_add, Int.toNat_natCast] at hpart
  rw [hsum, hpart]
  simp only [P, Z, div_eq_mul_inv, one_mul, mul_comm]

end HalfSpaceKPZ.Polymer
