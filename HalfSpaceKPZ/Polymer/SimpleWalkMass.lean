module

public import HalfSpaceKPZ.Polymer.WalkReflection
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-! # Binomial formula and parity for the simple-walk kernel -/

public section

namespace HalfSpaceKPZ.Polymer

theorem walkEnd_eq_count (i : ℤ) (word : List Bool) :
    walkEnd i word = i + 2 * (word.count true : ℤ) - word.length := by
  induction word generalizing i with
  | nil => simp [walkEnd]
  | cons b bs ih =>
    cases b <;> simp [walkEnd, ih] <;> omega

private def positiveStepsEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun word := Finset.univ.filter fun i ↦ word i = true
  invFun s i := decide (i ∈ s)
  left_inv word := by
    funext i
    cases h : word i <;> simp [h]
  right_inv s := by ext i; simp

private theorem walkEnd_eq_positiveSteps {n : ℕ} (word : Fin n → Bool) :
    walkEnd 0 (List.ofFn word) = 2 * ((positiveStepsEquiv n word).card : ℤ) - n := by
  rw [walkEnd_eq_count, List.length_ofFn, List.count_ofFn, zero_add]
  rfl

theorem simpleWalkMass_nonneg (n : ℕ) (j : ℤ) : 0 ≤ simpleWalkMass n j := by
  unfold simpleWalkMass walkTransitionMass
  apply Finset.sum_nonneg
  intro word _
  split
  · exact wordMass_nonneg _ _ _
  · rfl

/-- A simple walk at displacement `2k - n` has exactly `k` positive increments. -/
theorem simpleWalkMass_eq_choose (n k : ℕ) :
    simpleWalkMass n (2 * (k : ℤ) - (n : ℤ)) = (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) := by
  unfold simpleWalkMass walkTransitionMass
  simp only [wordMass_full, List.length_ofFn]
  calc
    _ = ∑ s : Finset (Fin n), if s.card = k then (1 / 2 : ℝ) ^ n else 0 := by
      apply Fintype.sum_equiv (positiveStepsEquiv n)
      intro word
      rw [walkEnd_eq_positiveSteps]
      have h : (2 * ((positiveStepsEquiv n word).card : ℤ) - (n : ℤ) = 2 * (k : ℤ) - (n : ℤ)) ↔
          (positiveStepsEquiv n word).card = k := by omega
      simp [h]
    _ = ∑ _ ∈ Finset.univ.powersetCard k, (1 / 2 : ℝ) ^ n := by
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp [Finset.mem_powersetCard]
    _ = _ := by
      simp [Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

theorem simpleWalkMass_eq_zero_of_not_even (n : ℕ) (j : ℤ) (h : ¬ Even ((n : ℤ) + j)) :
    simpleWalkMass n j = 0 := by
  unfold simpleWalkMass walkTransitionMass
  apply Finset.sum_eq_zero
  intro word _
  split
  · rename_i hend
    apply False.elim (h ⟨(positiveStepsEquiv n word).card, ?_⟩)
    rw [walkEnd_eq_positiveSteps] at hend
    omega
  · rfl

theorem simpleWalkMass_eq_zero_of_outside (n : ℕ) (j : ℤ) (h : (n : ℤ) < |j|) :
    simpleWalkMass n j = 0 := by
  unfold simpleWalkMass walkTransitionMass
  apply Finset.sum_eq_zero
  intro word _
  split
  · rename_i hend
    have hc : (positiveStepsEquiv n word).card ≤ n := by
      simpa using Finset.card_le_univ (positiveStepsEquiv n word)
    rw [walkEnd_eq_positiveSteps] at hend
    exact False.elim (not_lt_of_ge (abs_le.mpr ⟨by omega, by omega⟩) h)
  · rfl

end HalfSpaceKPZ.Polymer
