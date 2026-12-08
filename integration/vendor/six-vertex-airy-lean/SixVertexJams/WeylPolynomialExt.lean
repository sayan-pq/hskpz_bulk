import SixVertexJams.WeylChamberIntegral
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite

namespace SixVertexJams.Dyson

open Set MvPolynomial

/-- A polynomial identity on the strict Weyl chamber holds everywhere. -/
theorem mvPolynomial_eq_of_eq_on_strictChamber {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x ∈ strictChamber n, eval x p = eval x q) : p = q := by
  let I (i : Fin n) := Ioo (i.val : ℝ) ((i.val : ℝ) + 1)
  have hI (i : Fin n) : (I i).Infinite := Ioo_infinite (lt_add_of_pos_right _ zero_lt_one)
  apply MvPolynomial.funext_set I hI
  intro x hx
  apply h x
  intro i j hij
  have h₁ := (hx i (mem_univ i)).2
  have h₂ := (hx j (mem_univ j)).1
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
  exact h₁.trans_le (hij'.trans h₂.le)

end SixVertexJams.Dyson
