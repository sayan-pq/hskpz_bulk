module

public import HalfSpaceKPZ.Polymer.SimpleWalkMass
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Finite image formula for the tilted reflected walk -/

public section

namespace HalfSpaceKPZ.Polymer

private theorem q_zero (j : ℤ) : simpleWalkMass 0 j = if j = 0 then 1 else 0 := by
  rw [simpleWalkMass, walkTransitionMass_zero]
  simp only [terminalMass, eq_comm]

private theorem q_zero_of_gt {n : ℕ} {j : ℤ} (h : (n : ℤ) < j) :
    simpleWalkMass n j = 0 :=
  simpleWalkMass_eq_zero_of_outside n j (h.trans_le (le_abs_self j))

private theorem q_succ (n : ℕ) (j : ℤ) :
    simpleWalkMass (n + 1) j = (simpleWalkMass n (j - 1) + simpleWalkMass n (j + 1)) / 2 := by
  rw [simpleWalkMass, walkTransitionMass_succ, walkTransitionMass_full, walkTransitionMass_full]
  norm_num [stepMass]
  ring

/-- Images strictly beyond the first reflection. The support of `q_n` permits the cutoff `n`. -/
@[expose] noncomputable def robinImageTail (r : ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  ∑ s ∈ Finset.range n, (r ^ 2 - 1) * r ^ s * simpleWalkMass n (z + 2 * ((s : ℤ) + 1))

theorem robinImageTail_succ (r : ℝ) (n : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    robinImageTail r (n + 1) z =
      (robinImageTail r n (z - 1) + robinImageTail r n (z + 1)) / 2 := by
  unfold robinImageTail
  rw [Finset.sum_range_succ,
    q_zero_of_gt (show ((n + 1 : ℕ) : ℤ) < z + 2 * ((n : ℤ) + 1) by omega),
    mul_zero, add_zero]
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [q_succ]
  rw [show z + 2 * ((s : ℤ) + 1) - 1 = z - 1 + 2 * ((s : ℤ) + 1) by omega,
    show z + 2 * ((s : ℤ) + 1) + 1 = z + 1 + 2 * ((s : ℤ) + 1) by omega]
  ring

/-- Shifting the image series exposes its first coefficient and multiplies the rest by `r`. -/
theorem robinImageTail_shift (r : ℝ) (n : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    robinImageTail r n (z - 1) = (r ^ 2 - 1) * simpleWalkMass n (z + 1) +
      r * robinImageTail r n (z + 1) := by
  cases n with
  | zero =>
    unfold robinImageTail
    rw [q_zero_of_gt (by omega : (0 : ℤ) < z + 1)]
    simp
  | succ n =>
    unfold robinImageTail
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    rw [q_zero_of_gt (show ((n + 1 : ℕ) : ℤ) < z + 1 + 2 * ((n : ℤ) + 1) by omega)]
    simp only [mul_zero, add_zero, pow_zero, mul_one, Int.natCast_zero, zero_add]
    rw [show z - 1 + 2 = z + 1 by omega, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show z - 1 + 2 * (((s + 1 : ℕ) : ℤ) + 1) = z + 1 + 2 * ((s : ℤ) + 1) by omega,
      pow_succ]
    ring

/-- Raw image kernel, before the special normalization at a terminal wall visit. -/
@[expose] noncomputable def robinImageKernel (r : ℝ) (n : ℕ) (i j : ℤ) : ℝ :=
  simpleWalkMass n (j - i) + r * simpleWalkMass n (j + i) + robinImageTail r n (j + i)

theorem robinImageKernel_succ_interior (r : ℝ) (n : ℕ) {i j : ℤ}
    (hi : 0 < i) (hj : 0 ≤ j) :
    robinImageKernel r (n + 1) i j =
      (robinImageKernel r n (i + 1) j + robinImageKernel r n (i - 1) j) / 2 := by
  unfold robinImageKernel
  rw [q_succ, q_succ, robinImageTail_succ _ _ (show 0 ≤ j + i by omega)]
  rw [show j - (i + 1) = j - i - 1 by omega, show j - (i - 1) = j - i + 1 by omega,
    show j + (i + 1) = j + i + 1 by omega, show j + (i - 1) = j + i - 1 by omega]
  ring

theorem robinImageKernel_succ_wall (m : ℝ) (n : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    robinImageKernel (2 * m - 1) (n + 1) 0 j =
      m * robinImageKernel (2 * m - 1) n 1 j := by
  unfold robinImageKernel
  simp only [sub_zero, add_zero]
  rw [q_succ, robinImageTail_succ _ _ hj, robinImageTail_shift _ _ hj]
  ring

/-- Finite image formula for every nonnegative start and target. The lattice path convention
counts departures from the wall, so the raw image kernel is multiplied by `2m` at target zero. -/
theorem robinImageKernel_eq_terminalFactor_mul_reflectedTiltedTransition (m : ℝ) (n : ℕ)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    robinImageKernel (2 * m - 1) n i j =
      (if j = 0 then 2 * m else 1) * reflectedTiltedTransition m n i j := by
  induction n generalizing i with
  | zero =>
    rw [robinImageKernel, reflectedTiltedTransition_zero]
    simp only [hi, and_true]
    have hsub : j - i = 0 ↔ i = j := by omega
    have hadd : j + i = 0 ↔ j = 0 ∧ i = 0 := by omega
    simp only [q_zero, hsub, hadd]
    by_cases h0 : j = 0
    · subst j
      by_cases hi0 : i = 0 <;> simp [robinImageTail, hi0]
    · simp [robinImageTail, h0]
  | succ n ih =>
    by_cases hi0 : i = 0
    · subst i
      rw [robinImageKernel_succ_wall _ _ hj, reflectedTiltedTransition_succ_wall,
        ih (by norm_num : (0 : ℤ) ≤ 1)]
      ring
    · have hi' : 0 < i := lt_of_le_of_ne hi (Ne.symm hi0)
      rw [robinImageKernel_succ_interior _ _ hi' hj, reflectedTiltedTransition_succ_interior _ _ hi',
        ih (by omega : 0 ≤ i + 1), ih (by omega : 0 ≤ i - 1)]
      ring

/-- The terminal lattice normalization in (2.13), including a terminal wall visit. The
additional factor (m^{-1}) at the wall is harmless in the diffusive limit (m 	o 1). -/
theorem normalized_reflectedTiltedTransition_eq_robinImageKernel {m : ℝ} (hm : m ≠ 0)
    (n : ℕ) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (scale : ℝ) :
    (if j = 0 then scale else scale / 2) * reflectedTiltedTransition m n i j =
      (scale / 2) * (robinImageKernel (2 * m - 1) n i j / (if j = 0 then m else 1)) := by
  rw [robinImageKernel_eq_terminalFactor_mul_reflectedTiltedTransition m n hi hj]
  by_cases h0 : j = 0
  · simp only [h0, ite_true]
    field_simp [hm]
  · simp [h0]

end HalfSpaceKPZ.Polymer
