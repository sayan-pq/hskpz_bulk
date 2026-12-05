module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local shape identities for geometric RSK

These identities track the diagonal product, reciprocal energy, and symmetric
alternating log product through a local insertion. Identifying these scalar
sequences with the coordinates of the finite array sweep remains open.
-/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The alternating sum of the logarithms, starting at the southeast corner. -/
@[expose] def logAlternating : List ℝ → ℝ
  | [] => 0
  | a :: as => a - logAlternating as

/-- On the diagonal of a symmetric insertion, the old entry and the adjacent
off-diagonal entry are represented by their logs. The final predecessor is
at the northwest corner and subtracts the constant `c`, which is `log 2`
for symmetric geometric RSK. -/
@[expose] def symmetricLogDiagonalTail (c : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => []
  | [(a, b)] => [b - a - c]
  | (a, b) :: (a', b') :: fs => (b + b' - a) :: symmetricLogDiagonalTail c ((a', b') :: fs)

/-- Intermediate incoming sums cancel from the product of the changed diagonal. -/
theorem prod_diagonal_update (s u : ℕ → ℝ) (hs : ∀ j, s j ≠ 0) (k : ℕ) :
    s 0 * (∏ j ∈ Finset.range k, (u j * s (j + 1) / s j)) =
      s k * ∏ j ∈ Finset.range k, u j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]
    field_simp [hs k]

end HalfSpaceKPZ.Polymer
