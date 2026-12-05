module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conversion from the optimized renewal bound to a Gamma denominator -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

private theorem Gamma_half_order_le (k : ℕ) :
    Gamma (((k : ℝ) + 1) / 2) ≤ (1 + sqrt π) * (sqrt ((k : ℝ) + 1)) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [Nat.cast_zero, zero_add, Gamma_one_half_eq, pow_zero, mul_one, le_add_iff_nonneg_left, zero_le_one]
  | one =>
    rw [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one, pow_one]
    have hs : 1 ≤ sqrt ((1 : ℝ) + 1) := by
      simpa only [sqrt_one] using sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 1 + 1)
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sqrt_nonneg _)) hs
  | more k ih _ =>
    have harg : (((k + 2 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by push_cast; ring
    have hs : sqrt ((k : ℝ) + 1) ≤ sqrt ((k : ℝ) + 3) := sqrt_le_sqrt (by linarith)
    have ha : 0 ≤ ((k : ℝ) + 1) / 2 := by positivity
    have hb : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [harg, Gamma_add_one (by positivity)]
    calc
      _ ≤ ((k : ℝ) + 1) / 2 * ((1 + sqrt π) * sqrt ((k : ℝ) + 1) ^ k) :=
        mul_le_mul_of_nonneg_left ih ha
      _ ≤ ((k : ℝ) + 3) * ((1 + sqrt π) * sqrt ((k : ℝ) + 3) ^ k) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hs _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        have hk : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
        rw [hk, pow_add, sq_sqrt (by positivity : (0 : ℝ) ≤ k + 3)]
        ring

private theorem succ_sq_le_four_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := by
  have h : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [pow_right_comm, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]

/-- The polynomial longest-gap factor is absorbed into the exponential
constant after optimizing the discount at the order of the chaos. -/
theorem exists_gamma_denominator_bound {C D E : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
      E ^ k * C * ((k : ℝ) + 1) ^ 2 * (D / sqrt ((k : ℝ) + 1)) ^ k ≤
        K ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2) := by
  let K := max (C * (1 + sqrt π)) (E * 4 * D)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK, fun k ↦ ?_⟩
  have hs : 0 < sqrt ((k : ℝ) + 1) := sqrt_pos.2 (by positivity)
  apply (le_div_iff₀ (Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 2))).2
  calc
    _ ≤ (E ^ k * C * ((k : ℝ) + 1) ^ 2 * (D / sqrt ((k : ℝ) + 1)) ^ k) *
        ((1 + sqrt π) * sqrt ((k : ℝ) + 1) ^ k) :=
      mul_le_mul_of_nonneg_left (Gamma_half_order_le k) (by positivity)
    _ = (C * (1 + sqrt π)) * ((k : ℝ) + 1) ^ 2 * (E * D) ^ k := by
      rw [div_pow, mul_pow]
      field_simp [hs.ne']
    _ ≤ (C * (1 + sqrt π)) * (4 : ℝ) ^ k * (E * D) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (succ_sq_le_four_pow k) (by positivity)) (by positivity)
    _ = (E * 4 * D) ^ k * (C * (1 + sqrt π)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ K ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (le_max_left _ _)
        (by positivity) (pow_nonneg hK.le _)

end HalfSpaceKPZ.Polymer
