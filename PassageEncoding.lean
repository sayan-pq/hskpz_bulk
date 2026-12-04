import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.ToAdditive

/-! The algebraic encoding of rows by partial sums or products in Lou,
Lemma 3.4. The path identities identifying the entries with passage data
are the input to this encoding. -/

namespace HalfSpaceTower

@[to_additive partialSums]
def partialProducts {A : Type*} [Monoid A] (row : ℕ → A) (n : ℕ) : A :=
  Nat.rec 1 (fun k previous => previous * row k) n

/-- The first n cumulative products determine the first n entries. In additive
notation this says the same for cumulative sums. -/
@[to_additive partialSums_injOn_prefix]
theorem partialProducts_injOn_prefix {A : Type*} [LeftCancelMonoid A]
    {row other : ℕ → A} {n : ℕ}
    (h : ∀ k ≤ n, partialProducts row k = partialProducts other k) :
    ∀ k < n, row k = other k := by
  intro k hk
  have hs := h (k + 1) (Nat.succ_le_of_lt hk)
  change partialProducts row k * row k = partialProducts other k * other k at hs
  rw [h k (Nat.le_of_lt hk)] at hs
  exact mul_left_cancel hs

#print axioms partialProducts_injOn_prefix
#print axioms partialSums_injOn_prefix

end HalfSpaceTower
