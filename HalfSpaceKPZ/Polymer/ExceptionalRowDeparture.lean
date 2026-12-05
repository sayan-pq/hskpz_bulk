module

public import HalfSpaceKPZ.Polymer.PolymerFold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Splitting a directed polymer at its first departure from a row -/

public section

namespace HalfSpaceKPZ.Polymer

open scoped BigOperators

/-- The inclusive horizontal prefix of length (k+1) along the initial row. -/
@[expose] def initialRowPrefix {R : Type*} [CommMonoid R]
    (w : Site → R) (left row : ℤ) (k : ℕ) : R :=
  ∏ i ∈ Finset.range (k + 1), w (left + i, row)

/-- Split at the first step that increases the second coordinate. The initial
row contributes columns (0,ldots,k); the independent bulk term starts one
row above column (k) and includes that vertex. -/
theorem partition_eq_sum_first_row_departure {R : Type*} [CommSemiring R]
    (w : Site → R) (left row upper : ℤ) (hr : row < upper) (n : ℕ) :
    partition w (left, row) (left + n, upper) =
      ∑ k ∈ Finset.range (n + 1),
        initialRowPrefix w left row k * partition w (left + k, row + 1) (left + n, upper) := by
  induction n generalizing left with
  | zero =>
      have ht : 0 < stepCount (left, row) (left, upper) := by
        unfold stepCount time
        omega
      have hz : partition w (left + 1, row) (left, upper) = 0 :=
        partition_eq_zero_of_not_le w (by simp)
      simp [partition_eq_first_step w ht, step, hz, initialRowPrefix]
  | succ n ih =>
      have ht : 0 < stepCount (left, row) (left + (n + 1 : ℕ), upper) := by
        unfold stepCount time
        push_cast
        omega
      have htarget : left + ((n + 1 : ℕ) : ℤ) = left + 1 + n := by push_cast; omega
      rw [partition_eq_first_step w ht]
      simp only [step, ite_true, Bool.false_eq_true, ite_false]
      rw [htarget, ih, mul_add, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hcol : left + (↑(k + 1) : ℤ) = left + 1 + k := by push_cast; omega
        rw [hcol, ← mul_assoc]
        congr 1
        simp only [initialRowPrefix]
        conv_rhs => rw [Finset.prod_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
        rw [mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        congr 1
        omega
      · simp [initialRowPrefix]


/-- Use the exceptional weights on the designated row and the original weights elsewhere. -/
@[expose] def replaceRowWeights {R : Type*}
    (bulk : Site → R) (exceptional : ℤ → R) (row : ℤ) (p : Site) : R :=
  if p.2 = row then exceptional p.1 else bulk p

private theorem pathWeight_replaceRowWeights_of_above {R : Type*} [CommMonoid R]
    (bulk : Site → R) (exceptional : ℤ → R) {row : ℤ} {p : Site} (hp : row < p.2)
    (steps : List Bool) :
    pathWeight (replaceRowWeights bulk exceptional row) p steps = pathWeight bulk p steps := by
  induction steps generalizing p with
  | nil => simp [replaceRowWeights, hp.ne']
  | cons b steps ih =>
      rw [pathWeight_cons, pathWeight_cons, ih]
      · simp [replaceRowWeights, hp.ne']
      · cases b <;> simp [step] <;> omega

theorem partition_replaceRowWeights_of_above {R : Type*} [CommSemiring R]
    (bulk : Site → R) (exceptional : ℤ → R) {row : ℤ} {p q : Site} (hp : row < p.2) :
    partition (replaceRowWeights bulk exceptional row) p q = partition bulk p q := by
  simp only [partition, pathWeight_replaceRowWeights_of_above bulk exceptional hp]

/-- The usual inclusive normalization at arbitrary parity, with one power
of the scale for each visited vertex and one for the point-to-point density. -/
@[expose] def scaledSitePartition {R : Type*} [CommSemiring R]
    (a : R) (w : Site → R) (p q : Site) : R :=
  a ^ (stepCount p q + 2) * partition w p q

/-- A normalized first-departure term is the prefix product of the
rescaled exceptional weights times the normalized ordinary bulk partition.
Every departure column occurs, with no parity restriction on the bulk start. -/
theorem scaledSitePartition_replaceRowWeights_eq_sum {R : Type*} [CommSemiring R]
    (a : R) (bulk : Site → R) (exceptional : ℤ → R)
    (left row upper : ℤ) (hr : row < upper) (n : ℕ) :
    scaledSitePartition a (replaceRowWeights bulk exceptional row) (left, row) (left + n, upper) =
      ∑ k ∈ Finset.range (n + 1),
        (∏ i ∈ Finset.range (k + 1), (a * exceptional (left + i))) *
          scaledSitePartition a bulk (left + k, row + 1) (left + n, upper) := by
  unfold scaledSitePartition
  rw [partition_eq_sum_first_row_departure _ left row upper hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by
    rw [Finset.mem_range] at hk
    omega
  have hcount : stepCount (left, row) (left + n, upper) =
      k + 1 + stepCount (left + k, row + 1) (left + n, upper) := by
    unfold stepCount time
    dsimp only
    omega
  rw [partition_replaceRowWeights_of_above bulk exceptional (by simp),
    hcount, Finset.prod_mul_distrib]
  simp only [initialRowPrefix, replaceRowWeights, ite_true, Finset.prod_const,
    Finset.card_range, add_assoc, pow_add]
  ac_rfl

end HalfSpaceKPZ.Polymer

