import SixVertexJams.GeometricToeplitzQuadratic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Sqrt

/-!
# A uniform entry bound for padded Toeplitz inverses
-/

namespace SixVertexJams.SchurProcess

open Matrix

noncomputable section

def geometricInverseRowBound (a : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), |geometricInverseCoeff a m k|

theorem geometricInverseRowBound_nonneg (a : ℝ) (m : ℕ) :
    0 ≤ geometricInverseRowBound a m :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem sum_abs_geometricInversePolynomial_row (a : ℝ) (m n : ℕ) (i : Fin n) :
    (∑ j, |geometricToeplitzInversePolynomial a m n i j|) ≤ geometricInverseRowBound a m := by
  let C := geometricLowerInverse a m
  change (∑ j : Fin n, |C i.val j.val|) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => |C i.val j|)]
  have hcut : (∑ j ∈ Finset.range (i.val+1), |C i.val j|) =
      ∑ j ∈ Finset.range n, |C i.val j| := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
    intro k _ hk
    have h : ¬ k ≤ i.val := by
      simp only [Finset.mem_range] at hk
      omega
    simp [C, geometricLowerInverse, lowerToeplitz, h]
  rw [← hcut]
  have hrow : (∑ j ∈ Finset.range (i.val+1), |C i.val j|) =
      ∑ j ∈ Finset.range (i.val+1), |geometricInverseCoeff a m (i.val-j)| := by
    apply Finset.sum_congr rfl
    intro j hj
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [C, geometricLowerInverse, lowerToeplitz, hle]
  rw [hrow]
  have hflip := Finset.sum_range_reflect (fun j => |geometricInverseCoeff a m j|) (i.val+1)
  rw [Nat.add_sub_cancel] at hflip
  rw [hflip, geometricInverseRowBound]
  rcases le_total i.val m with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1))
      (fun _ _ _ => abs_nonneg _)
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [geometricInverseCoeff_eq_zero (by omega : m < j), abs_zero]

theorem abs_geometricToeplitzGram_inv_le {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (m n : ℕ) (i j : Fin n) :
    |(geometricToeplitzGram a m n)⁻¹ i j| ≤ geometricInverseRowBound a m ^ 2 := by
  let L := geometricInverseRowBound a m
  let A := geometricToeplitzGram a m n
  let B := geometricToeplitzTransferArray a m n
  let C := geometricToeplitzInversePolynomial a m n
  let x (i : Fin n) := A⁻¹ i j
  let y := B *ᵥ x
  have hL : 0 ≤ L := geometricInverseRowBound_nonneg a m
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (geometricToeplitzGram_posDef ha ha' m n).det_pos.ne'
  have hAx (k : Fin n) : (A *ᵥ x) k = (1 : Matrix (Fin n) (Fin n) ℝ) k j := by
    change (A * A⁻¹) k j = _
    rw [Matrix.mul_nonsing_inv A hA]
  have hQ : x ⬝ᵥ (A *ᵥ x) = x j := by
    simp only [dotProduct, hAx, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hCB : C * B = 1 := geometricToeplitzInversePolynomial_mul_transferArray a m n
  have hCy : C *ᵥ y = x := by
    change C *ᵥ (B *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  have hsq (k : Fin n) : (y k)^2 ≤ x j := by
    have h := (summable_geometricToeplitzQuadratic_sq ha ha' m n x).le_tsum k.val
      (fun l _ => sq_nonneg _)
    change (y k)^2 ≤ _
    rw [← hQ, geometricToeplitzQuadratic_eq_tsum_sq ha ha']
    exact h
  have hAbs (k : Fin n) : |y k| ≤ Real.sqrt (x j) := Real.abs_le_sqrt (hsq k)
  have hRelaxed (k : Fin n) : |x k| ≤ L * Real.sqrt (x j) := by
    rw [← congrFun hCy k]
    change |∑ l, C k l * y l| ≤ _
    calc
      _ ≤ ∑ l, |C k l * y l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |C k l| * Real.sqrt (x j) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hAbs l) (abs_nonneg _)
      _ = (∑ l, |C k l|) * Real.sqrt (x j) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_geometricInversePolynomial_row a m n k)
        (Real.sqrt_nonneg _)
  have hxj : 0 ≤ x j := (sq_nonneg (y j)).trans (hsq j)
  have hS : Real.sqrt (x j) ≤ L := by
    by_contra! h
    have hP := mul_pos (sub_pos.mpr h) (lt_of_le_of_lt hL h)
    have hE := Real.sq_sqrt hxj
    have hJ := hRelaxed j
    rw [abs_of_nonneg hxj] at hJ
    nlinarith only [hP, hE, hJ]
  exact (hRelaxed i).trans (by simpa [pow_two] using mul_le_mul_of_nonneg_left hS hL)

end

end SixVertexJams.SchurProcess
