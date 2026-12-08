import SixVertexJams.GeometricToeplitzSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact interior columns of a geometric Toeplitz inverse
-/

namespace SixVertexJams.SchurProcess

open scoped BigOperators

noncomputable section

/-- Lower triangular Toeplitz array of a sequence indexed from zero. -/
def lowerToeplitz (b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then b (i - j) else 0

theorem sum_lowerToeplitz_mul {M i j : ℕ} (hi : i < M) (a b : ℕ → ℝ) :
    (∑ k ∈ Finset.range M, lowerToeplitz a i k * lowerToeplitz b k j) =
      if j ≤ i then ∑ p ∈ Finset.antidiagonal (i - j), a p.2 * b p.1 else 0 := by
  by_cases hj : j ≤ i
  · rw [if_pos hj]
    have hI : Finset.Ico j (i + 1) ⊆ Finset.range M := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hI (fun k hk hn => by
      have hkr := Finset.mem_range.mp hk
      simp only [Finset.mem_Ico, not_and_or, not_lt] at hn
      rcases hn with hn | hn
      · simp [lowerToeplitz, if_neg hn]
      · simp [lowerToeplitz, if_neg (by omega : ¬ k ≤ i)])]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => a q * b p), Finset.sum_Ico_eq_sum_range]
    have hlen : i + 1 - j = i - j + 1 := by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr := Finset.mem_range.mp hk
    have h₁ : j + k ≤ i := by omega
    have h₂ : j ≤ j + k := by omega
    have h₃ : i - (j + k) = i - j - k := by omega
    simp [lowerToeplitz, h₁, h₂, h₃]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · simp [lowerToeplitz, if_neg (by omega : ¬ j ≤ k)]
    · simp [lowerToeplitz, if_neg hk]

/-- The transfer and its inverse polynomial multiply to the identity on
any finite initial segment of the lower triangular arrays. -/
theorem sum_geometricTransferCoeff_mul_inverse (a : ℝ) (m M i j : ℕ) (hi : i < M) :
    (∑ k ∈ Finset.range M, lowerToeplitz (geometricTransferCoeff a m) i k *
      lowerToeplitz (geometricInverseCoeff a m) k j) = if i = j then 1 else 0 := by
  rw [sum_lowerToeplitz_mul hi]
  by_cases hj : j ≤ i
  · rw [if_pos hj]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [geometricTransfer_inverse_convolution]
    rw [if_congr (show i - j = 0 ↔ i = j by omega) rfl rfl]
  · rw [if_neg hj, if_neg (by omega : i ≠ j)]

theorem sum_geometricInverseCoeff_mul_transfer (a : ℝ) (m M i j : ℕ) (hi : i < M) :
    (∑ k ∈ Finset.range M, lowerToeplitz (geometricInverseCoeff a m) i k *
      lowerToeplitz (geometricTransferCoeff a m) k j) = if i = j then 1 else 0 := by
  rw [sum_lowerToeplitz_mul hi]
  by_cases hj : j ≤ i
  · rw [if_pos hj]
    have h : (∑ p ∈ Finset.antidiagonal (i - j),
      geometricInverseCoeff a m p.2 * geometricTransferCoeff a m p.1) =
      ∑ p ∈ Finset.antidiagonal (i - j),
        geometricTransferCoeff a m p.1 * geometricInverseCoeff a m p.2 :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h, geometricTransfer_inverse_convolution]
    rw [if_congr (show i - j = 0 ↔ i = j by omega) rfl rfl]
  · rw [if_neg hj, if_neg (by omega : i ≠ j)]

theorem lowerToeplitz_inverseCoeff_vanishes {a : ℝ} {m i j : ℕ} (h : j + m < i) :
    lowerToeplitz (geometricInverseCoeff a m) i j = 0 := by
  rw [lowerToeplitz, if_pos (by omega : j ≤ i)]
  exact geometricInverseCoeff_eq_zero (by omega)

/-- The vanishing of the inverse below the finite band lets the finite
summation extend across all later rows without altering the convolution. -/
theorem sum_geometricTransferCoeff_mul_inverse_of_cutoff (a : ℝ) (m M i j : ℕ)
    (hM : j + m < M) :
    (∑ k ∈ Finset.range M, lowerToeplitz (geometricTransferCoeff a m) i k *
      lowerToeplitz (geometricInverseCoeff a m) k j) = if i = j then 1 else 0 := by
  let K := max M (i + 1)
  have h1 : M ≤ K := le_max_left _ _
  have hi : i < K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [← sum_geometricTransferCoeff_mul_inverse a m K i j hi]
  apply Finset.sum_subset (Finset.range_mono h1)
  intro k _ hk
  rw [lowerToeplitz_inverseCoeff_vanishes (a := a) (by simp at hk; omega : j + m < k), mul_zero]

end

end SixVertexJams.SchurProcess
