import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Real.Basic

open scoped BigOperators

namespace SixVertexJams

/-- The lattice weight inequality implies comparison of normalized probabilities of
increasing events, as used in Lemma 2.2. -/
theorem latticeStochasticDomination {α : Type*} [DistribLattice α] [Fintype α]
    (wMinus wPlus : α → ℝ) (hMinus : ∀ x, 0 ≤ wMinus x) (hPlus : ∀ x, 0 ≤ wPlus x)
    (zMinus : 0 < ∑ x, wMinus x) (zPlus : 0 < ∑ x, wPlus x)
    (h : ∀ x y, wMinus x * wPlus y ≤ wMinus (x ⊓ y) * wPlus (x ⊔ y))
    (E : α → Prop) [DecidablePred E] (hE : ∀ ⦃x y⦄, x ≤ y → E x → E y) :
    (∑ x ∈ Finset.univ.filter E, wMinus x) / (∑ x, wMinus x) ≤
      (∑ x ∈ Finset.univ.filter E, wPlus x) / (∑ x, wPlus x) := by
  let eventWeight (w : α → ℝ) (x : α) : ℝ := if E x then w x else 0
  have eventWeight_nonneg (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (x : α) : 0 ≤ eventWeight w x := by
    unfold eventWeight
    split_ifs
    · exact hw x
    · exact le_rfl
  apply (div_le_div_iff₀ zMinus zPlus).mpr
  simp only [Finset.sum_filter]
  have hEvent : ∀ x y, eventWeight wMinus x * wPlus y ≤
      wMinus (x ⊓ y) * eventWeight wPlus (x ⊔ y) := by
    intro x y
    by_cases hx : E x
    · simpa only [eventWeight, if_pos hx, if_pos (hE le_sup_left hx)] using h x y
    · simpa only [eventWeight, if_neg hx, zero_mul] using
        mul_nonneg (hMinus (x ⊓ y)) (eventWeight_nonneg wPlus hPlus (x ⊔ y))
  exact (four_functions_theorem_univ (eventWeight wMinus) wPlus wMinus (eventWeight wPlus)
    (eventWeight_nonneg wMinus hMinus) hPlus hMinus (eventWeight_nonneg wPlus hPlus) hEvent).trans_eq
      (mul_comm _ _)

namespace RowBridge

/-- Nonnegativity of the ordered `2 × 2` minors of a kernel. -/
def TotallyPositive2 {α : Type*} [Preorder α] (K : α → α → ℝ) : Prop :=
  ∀ a c b d, a ≤ c → b ≤ d → K a d * K c b ≤ K a b * K c d

/-- The two-coordinate portion of the row-bridge lattice weight inequality. -/
theorem totallyPositive2_lattice {α : Type*} [LinearOrder α] {K : α → α → ℝ}
    (hK : TotallyPositive2 K) (a b c d : α) :
    K a b * K c d ≤ K (min a c) (min b d) * K (max a c) (max b d) := by
  rcases le_total a c with hac | hca
  · rcases le_total b d with hbd | hdb
    · rw [min_eq_left hac, max_eq_right hac, min_eq_left hbd, max_eq_right hbd]
    · rw [min_eq_left hac, max_eq_right hac, min_eq_right hdb, max_eq_left hdb]
      exact hK a c d b hac hdb
  · rcases le_total b d with hbd | hdb
    · rw [min_eq_right hca, max_eq_left hca, min_eq_left hbd, max_eq_right hbd,
        mul_comm (K a b)]
      exact hK c a b d hca hbd
    · rw [min_eq_right hca, max_eq_left hca, min_eq_right hdb, max_eq_left hdb,
        mul_comm (K a b)]

/-- One coordinate pair contributes a factor to a law on path arrays. -/
theorem totallyPositive2_pathCoordinates {α ι : Type*} [LinearOrder α] {K : α → α → ℝ}
    (hK : TotallyPositive2 K) (i j : ι) (x y : ι → α) :
    K (x i) (x j) * K (y i) (y j) ≤
      K ((x ⊓ y) i) ((x ⊓ y) j) * K ((x ⊔ y) i) ((x ⊔ y) j) := by
  simpa only [Pi.inf_apply, Pi.sup_apply] using totallyPositive2_lattice hK (x i) (x j) (y i) (y j)

/-- The contact factor `ι(b − a)` of Section 2.2, in terms of its two columns.
The choice `η = 0` gives the strict ordering factor. -/
noncomputable def contactPair (η : ℝ) (a b : ℤ) : ℝ :=
  if a < b then 1 else if a = b then η else 0

private theorem contactPair_nonneg {η : ℝ} (hη : 0 ≤ η) (a b : ℤ) :
    0 ≤ contactPair η a b := by
  unfold contactPair
  split_ifs
  · exact zero_le_one
  · exact hη
  · exact le_rfl

/-- The staggered contact and strict ordering factors satisfy the ordered minor inequality. -/
theorem contactPair_totallyPositive2 {η : ℝ} (hη : 0 ≤ η) (hOne : η ≤ 1) :
    TotallyPositive2 (contactPair η) := by
  intro a c b d hac hbd
  rcases lt_trichotomy c b with hcb | hcb | hbc
  · have hab : a < b := lt_of_le_of_lt hac hcb
    have hcd : c < d := lt_of_lt_of_le hcb hbd
    have had : a < d := lt_of_le_of_lt hac hcd
    simp only [contactPair, if_pos hab, if_pos hcb, if_pos hcd, if_pos had]
    exact le_rfl
  · subst c
    rcases hac.eq_or_lt with hab | hab
    · subst a
      rw [mul_comm]
    · rcases hbd.eq_or_lt with hbd | hbd
      · subst d
        exact le_rfl
      · simpa [contactPair, if_pos hab, if_pos hbd, if_pos (lt_trans hab hbd)] using hOne
  · rw [show contactPair η c b = 0 by
          simp [contactPair, not_lt_of_ge hbc.le, ne_of_gt hbc], mul_zero]
    exact mul_nonneg (contactPair_nonneg hη a b) (contactPair_nonneg hη c d)

/-- The step factor `w(b − a)` of (2.1), with `straight = b/a` and
`turnSquared = (c/a)²` in the paper's notation. -/
noncomputable def stepPair (straight turnSquared : ℝ) (a b : ℤ) : ℝ :=
  if a < b then turnSquared * straight ^ (b - a - 1).toNat
  else if a = b then straight else 0

private theorem stepPair_nonneg {straight turnSquared : ℝ}
    (hStraight : 0 ≤ straight) (hTurn : 0 ≤ turnSquared) (a b : ℤ) :
    0 ≤ stepPair straight turnSquared a b := by
  unfold stepPair
  split_ifs
  · exact mul_nonneg hTurn (pow_nonneg hStraight _)
  · exact hStraight
  · exact le_rfl

/-- The step factors satisfy the ordered minor inequality when `b ≤ c`. -/
theorem stepPair_totallyPositive2 {straight turnSquared : ℝ}
    (hStraight : 0 ≤ straight) (hTurn : 0 ≤ turnSquared) (hWeight : straight ^ 2 ≤ turnSquared) :
    TotallyPositive2 (stepPair straight turnSquared) := by
  intro a c b d hac hbd
  rcases lt_trichotomy c b with hcb | hcb | hbc
  · have hab : a < b := lt_of_le_of_lt hac hcb
    have hcd : c < d := lt_of_lt_of_le hcb hbd
    have had : a < d := lt_of_le_of_lt hac hcd
    have exponent : (d - a - 1).toNat + (b - c - 1).toNat =
        (b - a - 1).toNat + (d - c - 1).toNat := by omega
    simp only [stepPair, if_pos hab, if_pos hcb, if_pos hcd, if_pos had]
    calc
      _ = turnSquared ^ 2 * straight ^ ((d - a - 1).toNat + (b - c - 1).toNat) := by
        rw [pow_add]
        ring
      _ ≤ _ := le_of_eq (by
        rw [exponent, pow_add]
        ring)
  · subst c
    rcases hac.eq_or_lt with hab | hab
    · subst a
      rw [mul_comm]
    · rcases hbd.eq_or_lt with hbd | hbd
      · subst d
        exact le_rfl
      · have had : a < d := lt_trans hab hbd
        have exponent : (d - a - 1).toNat + 1 =
            2 + ((b - a - 1).toNat + (d - b - 1).toNat) := by omega
        simp only [stepPair, if_pos hab, if_pos had, if_pos hbd, lt_irrefl, if_false, if_true]
        calc
          _ = turnSquared * straight ^ ((d - a - 1).toNat + 1) := by
            rw [pow_succ, mul_assoc]
          _ = (turnSquared * straight ^ 2) *
                straight ^ ((b - a - 1).toNat + (d - b - 1).toNat) := by
            rw [exponent, pow_add, mul_assoc]
          _ ≤ (turnSquared * turnSquared) *
                straight ^ ((b - a - 1).toNat + (d - b - 1).toNat) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hTurn)
              (pow_nonneg hStraight _)
          _ = _ := by
            rw [pow_add]
            ring
  · rw [show stepPair straight turnSquared c b = 0 by
          simp [stepPair, not_lt_of_ge hbc.le, ne_of_gt hbc], mul_zero]
    exact mul_nonneg (stepPair_nonneg hStraight hTurn a b) (stepPair_nonneg hStraight hTurn c d)

/-- A lower wall set at `fMinus` can be moved to `fPlus` in the factor-level
lattice inequality. Here the kernel's first argument is the wall height. -/
theorem totallyPositive2_raiseLowerWall {α : Type*} [LinearOrder α] {K : α → α → ℝ}
    (hK : TotallyPositive2 K) {fMinus fPlus : α} (hf : fMinus ≤ fPlus) (x y : α) :
    K fMinus x * K fPlus y ≤ K fMinus (min x y) * K fPlus (max x y) := by
  simpa only [min_eq_left hf, max_eq_right hf] using
    totallyPositive2_lattice hK fMinus x fPlus y

/-- An upper wall set at `gMinus` can be moved to `gPlus` in the factor-level
lattice inequality. Here the kernel's second argument is the wall height. -/
theorem totallyPositive2_raiseUpperWall {α : Type*} [LinearOrder α] {K : α → α → ℝ}
    (hK : TotallyPositive2 K) {gMinus gPlus : α} (hg : gMinus ≤ gPlus) (x y : α) :
    K x gMinus * K y gPlus ≤ K (min x y) gMinus * K (max x y) gPlus := by
  simpa only [min_eq_left hg, max_eq_right hg] using
    totallyPositive2_lattice hK x gMinus y gPlus

/-- A lower-wall factor newly active in the upper law is applied at the maximum. -/
theorem addedLowerWall_lattice {α : Type*} [LinearOrder α] {w : α → ℝ}
    (hw : Monotone w) (x y : α) : w y ≤ w (max x y) :=
  hw (le_max_right x y)

/-- An upper-wall factor removed in the upper law is applied at the minimum. -/
theorem removedUpperWall_lattice {α : Type*} [LinearOrder α] {w : α → ℝ}
    (hw : Antitone w) (x y : α) : w x ≤ w (min x y) :=
  hw (min_le_left x y)

/-- Fixing ordered endpoint values preserves the factor inequality. -/
theorem endpoint_lattice {α : Type*} [LinearOrder α] {a b : α} (hab : a ≤ b) (x y : α) :
    (if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0) ≤
      (if min x y = a then 1 else 0) * (if max x y = b then 1 else 0) := by
  have nonnegative (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℝ) else 0) := by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  by_cases hx : x = a
  · by_cases hy : y = b
    · subst x
      subst y
      simp [min_eq_left hab, max_eq_right hab]
    · rw [if_neg hy, mul_zero]
      exact mul_nonneg (nonnegative _) (nonnegative _)
  · rw [if_neg hx, zero_mul]
    exact mul_nonneg (nonnegative _) (nonnegative _)

/-- Factorwise inequalities multiply to the lattice inequality for row-bridge
weights. Factors may encode steps, staggered contacts, walls, and endpoints. -/
theorem productWeight_lattice {α ι : Type*} [Lattice α] (factors : Finset ι)
    (wMinus wPlus : ι → α → ℝ)
    (hMinus : ∀ i ∈ factors, ∀ x, 0 ≤ wMinus i x)
    (hPlus : ∀ i ∈ factors, ∀ x, 0 ≤ wPlus i x)
    (h : ∀ i ∈ factors, ∀ x y, wMinus i x * wPlus i y ≤
      wMinus i (x ⊓ y) * wPlus i (x ⊔ y)) (x y : α) :
    (∏ i ∈ factors, wMinus i x) * (∏ i ∈ factors, wPlus i y) ≤
      (∏ i ∈ factors, wMinus i (x ⊓ y)) * (∏ i ∈ factors, wPlus i (x ⊔ y)) := by
  simp only [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i hi => mul_nonneg (hMinus i hi x) (hPlus i hi y))
    (fun i hi => h i hi x y)

end RowBridge
end SixVertexJams
