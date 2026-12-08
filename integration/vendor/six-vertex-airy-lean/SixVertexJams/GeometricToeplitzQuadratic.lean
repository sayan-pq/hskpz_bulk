import SixVertexJams.GeometricToeplitzGram
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Coercivity of the geometric Toeplitz Gram matrices
-/

namespace SixVertexJams.SchurProcess

open Matrix

noncomputable section

theorem geometricToeplitzQuadratic_eq_tsum_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (m n : ℕ) (x : Fin n → ℝ) :
    let B := geometricLowerTransfer a m
    x ⬝ᵥ (geometricToeplitzGram a m n *ᵥ x) =
      ∑' k : ℕ, (∑ i : Fin n, B k i.val * x i)^2 := by
  let B := geometricLowerTransfer a m
  let F (i j : Fin n) (k : ℕ) := x i * (B k i.val * B k j.val) * x j
  have hF (i j : Fin n) : Summable (F i j) :=
    ((summable_geometricLowerTransfer_mul ha ha' m i.val j.val).mul_left (x i)).mul_right (x j)
  have hQ (k : ℕ) : (∑ i : Fin n, B k i.val * x i)^2 = ∑ i, ∑ j, F i j k := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  change x ⬝ᵥ (geometricToeplitzGram a m n *ᵥ x) = ∑' k, (∑ i : Fin n, B k i.val * x i)^2
  simp_rw [hQ]
  simp only [dotProduct, Matrix.mulVec, geometricToeplitzGram, Matrix.of_apply, geometricToeplitzPairing]
  have h (i j : Fin n) :
      x i * ((∑' k, B k i.val * B k j.val) * x j) = ∑' k, F i j k := by
    have hh := summable_geometricLowerTransfer_mul ha ha' m i.val j.val
    rw [show ∑' k, F i j k = ∑' k, (x i * (B k i.val * B k j.val)) * x j by rfl,
      (hh.mul_left (x i)).tsum_mul_right, hh.tsum_mul_left, mul_assoc]
  change (∑ i : Fin n, x i * (∑ j : Fin n, (∑' k, B k i.val * B k j.val) * x j)) = _
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑' k, F i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      symm
      rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hF i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Summable.tsum_finsetSum (fun j _ => hF i j)]

theorem summable_geometricToeplitzQuadratic_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (m n : ℕ) (x : Fin n → ℝ) :
    Summable (fun k : ℕ => (∑ i : Fin n, geometricLowerTransfer a m k i.val * x i)^2) := by
  let F (i j : Fin n) (k : ℕ) :=
    (geometricLowerTransfer a m k i.val * geometricLowerTransfer a m k j.val) * (x i*x j)
  have hF (i j : Fin n) : Summable (F i j) :=
    (summable_geometricLowerTransfer_mul ha ha' m i.val j.val).mul_right (x i * x j)
  apply (summable_sum (s := Finset.univ) (fun i _ => summable_sum (s := Finset.univ)
    (fun j _ => hF i j))).congr
  intro k
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  ring

theorem geometricToeplitzGram_posDef {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m n : ℕ) :
    (geometricToeplitzGram a m n).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, geometricToeplitzGram, Matrix.of_apply,
      geometricToeplitzPairing]
    exact tsum_congr fun _ => mul_comm _ _
  · intro x hx
    let B := geometricToeplitzTransferArray a m n
    let C := geometricToeplitzInversePolynomial a m n
    have hCB : C * B = 1 := geometricToeplitzInversePolynomial_mul_transferArray a m n
    have hBx : B *ᵥ x ≠ 0 := by
      intro h
      apply hx
      have hh := congrArg (fun z : Fin n → ℝ => C *ᵥ z) h
      change C *ᵥ (B *ᵥ x) = C *ᵥ 0 at hh
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] at hh
      exact hh
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hBx
    have hrow : ∑ j : Fin n, geometricLowerTransfer a m i.val j.val * x j ≠ 0 := hi
    change 0 < x ⬝ᵥ (geometricToeplitzGram a m n *ᵥ x)
    rw [geometricToeplitzQuadratic_eq_tsum_sq ha ha']
    have h := (summable_geometricToeplitzQuadratic_sq ha ha' m n x).le_tsum i.val
      (fun _ _ => sq_nonneg _)
    exact (sq_pos_of_ne_zero hrow).trans_le h

/-- Away from the padding boundary an inverse column is exactly the product
of the two finite triangular inverse factors. -/
theorem geometricToeplitzGram_inv_apply {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {m n : ℕ} (i j : Fin n) (hj : j.val + m < n) :
    (geometricToeplitzGram a m n)⁻¹ i j =
      (geometricToeplitzInversePolynomial a m n * (geometricToeplitzInversePolynomial a m n)ᵀ) i j := by
  let A := geometricToeplitzGram a m n
  let P := geometricToeplitzInversePolynomial a m n * (geometricToeplitzInversePolynomial a m n)ᵀ
  have hI : IsUnit A.det := isUnit_iff_ne_zero.mpr (geometricToeplitzGram_posDef ha ha' m n).det_pos.ne'
  have h (k : Fin n) : (A * P) k j = (1 : Matrix (Fin n) (Fin n) ℝ) k j :=
    geometricToeplitzGram_mul_inverseProduct_apply ha ha' k j hj
  calc
    A⁻¹ i j = (A⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by rw [Matrix.mul_one]
    _ = (A⁻¹ * (A * P)) i j := by simp only [Matrix.mul_apply, h]
    _ = P i j := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hI, Matrix.one_mul]

end

end SixVertexJams.SchurProcess
