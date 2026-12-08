import SixVertexJams.GeometricToeplitzInverse

/-!
# Infinite geometric Gram matrix compressed to finitely many ranks
-/

namespace SixVertexJams.SchurProcess

open Matrix
open scoped BigOperators

noncomputable section

def geometricLowerTransfer (a : ℝ) (m i j : ℕ) : ℝ :=
  lowerToeplitz (geometricTransferCoeff a m) i j

def geometricLowerInverse (a : ℝ) (m i j : ℕ) : ℝ :=
  lowerToeplitz (geometricInverseCoeff a m) i j

theorem geometricLowerTransfer_nonneg {a : ℝ} (ha : 0 ≤ a) (m i j : ℕ) :
    0 ≤ geometricLowerTransfer a m i j := by
  unfold geometricLowerTransfer lowerToeplitz
  split_ifs
  · exact geometricTransferCoeff_nonneg ha _ _
  · exact le_rfl

theorem summable_geometricLowerTransfer {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m j : ℕ) :
    Summable (fun i => geometricLowerTransfer a m i j) := by
  apply (summable_nat_add_iff j).mp
  apply (summable_geometricTransferCoeff ha ha' m).congr
  intro i
  simp [geometricLowerTransfer, lowerToeplitz]

theorem geometricLowerTransfer_le {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m i j : ℕ) :
    geometricLowerTransfer a m i j ≤ ∑' k, geometricTransferCoeff a m k := by
  unfold geometricLowerTransfer lowerToeplitz
  split_ifs
  · exact geometricTransferCoeff_le_tsum ha ha' _ _
  · exact tsum_nonneg (geometricTransferCoeff_nonneg ha m)

theorem summable_geometricLowerTransfer_mul {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (m i j : ℕ) :
    Summable (fun k => geometricLowerTransfer a m k i * geometricLowerTransfer a m k j) := by
  let C := ∑' k, geometricTransferCoeff a m k
  exact ((summable_geometricLowerTransfer ha ha' m i).mul_right C).of_nonneg_of_le
    (fun _ => mul_nonneg (geometricLowerTransfer_nonneg ha _ _ _) (geometricLowerTransfer_nonneg ha _ _ _))
    (fun _ => mul_le_mul_of_nonneg_left (geometricLowerTransfer_le ha ha' _ _ _)
      (geometricLowerTransfer_nonneg ha _ _ _))

/-- Gram pairing of two columns on the half-infinite lattice. -/
def geometricToeplitzPairing (a : ℝ) (m i j : ℕ) : ℝ :=
  ∑' k, geometricLowerTransfer a m k i * geometricLowerTransfer a m k j

/-- Matrix of the pairing in the first `n` vacuum ranks. -/
def geometricToeplitzGram (a : ℝ) (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => geometricToeplitzPairing a m i j

def geometricToeplitzInversePolynomial (a : ℝ) (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => geometricLowerInverse a m i j

def geometricToeplitzTransferArray (a : ℝ) (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => geometricLowerTransfer a m i j

theorem geometricToeplitzTransferArray_mul_inversePolynomial (a : ℝ) (m n : ℕ) :
    geometricToeplitzTransferArray a m n * geometricToeplitzInversePolynomial a m n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, geometricToeplitzTransferArray, geometricToeplitzInversePolynomial, Matrix.of_apply]
  change (∑ k : Fin n, lowerToeplitz (geometricTransferCoeff a m) i.val k.val *
      lowerToeplitz (geometricInverseCoeff a m) k.val j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => lowerToeplitz (geometricTransferCoeff a m) i.val k *
      lowerToeplitz (geometricInverseCoeff a m) k j.val),
    sum_geometricTransferCoeff_mul_inverse _ _ _ _ _ i.isLt, Matrix.one_apply]
  simp only [Fin.ext_iff]

theorem geometricToeplitzInversePolynomial_mul_transferArray (a : ℝ) (m n : ℕ) :
    geometricToeplitzInversePolynomial a m n * geometricToeplitzTransferArray a m n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, geometricToeplitzTransferArray, geometricToeplitzInversePolynomial, Matrix.of_apply]
  change (∑ k : Fin n, lowerToeplitz (geometricInverseCoeff a m) i.val k.val *
      lowerToeplitz (geometricTransferCoeff a m) k.val j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => lowerToeplitz (geometricInverseCoeff a m) i.val k *
      lowerToeplitz (geometricTransferCoeff a m) k j.val),
    sum_geometricInverseCoeff_mul_transfer _ _ _ _ _ i.isLt, Matrix.one_apply]
  simp only [Fin.ext_iff]

theorem geometricToeplitzGram_mul_inversePolynomial_apply {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {m n : ℕ} (i j : Fin n) (hj : j.val + m < n) :
    (geometricToeplitzGram a m n * geometricToeplitzInversePolynomial a m n) i j =
      geometricToeplitzTransferArray a m n j i := by
  let B := geometricLowerTransfer a m
  let C := geometricLowerInverse a m
  unfold geometricToeplitzGram geometricToeplitzInversePolynomial geometricToeplitzTransferArray
  change (∑ t : Fin n, (∑' k, B k i.val * B k t.val) * C t.val j.val) = B j.val i.val
  have hZ (t : Fin n) := (summable_geometricLowerTransfer_mul ha ha' m i.val t.val)
  have hConv (k : ℕ) : (∑ t : Fin n, B k t.val * C t.val j.val) = if k = j.val then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => B k t * C t j.val)]
    exact sum_geometricTransferCoeff_mul_inverse_of_cutoff a m n k j.val hj
  calc
    _ = ∑ t : Fin n, ∑' k, B k i.val * B k t.val * C t.val j.val := by
      exact Finset.sum_congr rfl fun t _ => ((hZ t).tsum_mul_right (C t.val j.val)).symm
    _ = ∑' k, ∑ t : Fin n, B k i.val * B k t.val * C t.val j.val := by
      symm
      exact Summable.tsum_finsetSum fun t _ => (hZ t).mul_right _
    _ = ∑' k, if k = j.val then B k i.val else 0 := by
      apply tsum_congr
      intro k
      simp only [mul_assoc, ← Finset.mul_sum, hConv]
      split_ifs <;> simp
    _ = _ := by rw [tsum_eq_single j.val] <;> simp_all

/-- The compressed Gram matrix has exactly the predicted interior
inverse columns. Only the lowest finitely many padded ranks can differ. -/
theorem geometricToeplitzGram_mul_inverseProduct_apply {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {m n : ℕ} (i j : Fin n) (hj : j.val + m < n) :
    (geometricToeplitzGram a m n *
      (geometricToeplitzInversePolynomial a m n * (geometricToeplitzInversePolynomial a m n)ᵀ)) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  calc
    _ = ∑ k : Fin n, geometricToeplitzInversePolynomial a m n j k *
      geometricToeplitzTransferArray a m n k i := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ≤ j
      · rw [Matrix.transpose_apply, geometricToeplitzGram_mul_inversePolynomial_apply ha ha']
        · exact mul_comm _ _
        · exact ((Nat.add_le_add_right hk m).trans_lt hj)
      · have h0 : geometricToeplitzInversePolynomial a m n j k = 0 :=
          if_neg (show ¬ k.val ≤ j.val from hk)
        simp [Matrix.transpose_apply, h0]
    _ = (geometricToeplitzInversePolynomial a m n * geometricToeplitzTransferArray a m n) j i :=
      Matrix.mul_apply.symm
    _ = _ := by
      rw [geometricToeplitzInversePolynomial_mul_transferArray]
      by_cases hij : i = j
      · subst j
        rfl
      · simp [Matrix.one_apply, hij, Ne.symm hij]

end

end SixVertexJams.SchurProcess
