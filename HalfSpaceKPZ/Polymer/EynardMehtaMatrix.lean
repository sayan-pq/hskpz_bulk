module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.NoncommRing

/-! # The matrix determinant reduction for Eynard–Mehta -/

public section

namespace HalfSpaceKPZ.Polymer

open Matrix

variable {ι J R : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [CommRing R]

/-- The determinant of a gap compression of the extended kernel reduces
to the determinant with each propagation step compressed. The matrices
`H` and `Q` are the two propagation resolvents. -/
theorem det_eynardMehta_gap (B H Q D : Matrix J J R) (F : Matrix ι J R) (G : Matrix J ι R)
    (M : Matrix ι ι R) (hH : H*(1-B) = 1) (hQ : (1-B*(1-D))*Q = 1)
    (hM : M*(F*H*G) = 1) (hdetH : H.det = 1) (hdetQ : (1-B*(1-D)).det = 1) :
    (1-(H*G*M*F*H-(H-1))*D).det =
      M.det * (F*(1-D)*Q*G).det := by
  let A := 1-B*(1-D)
  let U := Q*G
  let V := M*F*H*D
  have hHA : H*A = 1+(H-1)*D := by
    calc
      _ = H*(1-B)+(H-H*(1-B))*D := by unfold A; noncomm_ring
      _ = _ := by rw [hH]
  have hAU : (H*A)*U = H*G := by
    change (H*A)*(Q*G) = H*G
    rw [Matrix.mul_assoc H, ← Matrix.mul_assoc A, hQ, Matrix.one_mul]
  have hFactor : 1-(H*G*M*F*H-(H-1))*D = (H*A)*(1-U*V) := by
    calc
      _ = H*A - (H*G)*V := by
        rw [hHA, Matrix.sub_mul]
        simp only [V, Matrix.mul_assoc]
        abel
      _ = _ := by rw [Matrix.mul_sub (H*A) 1 (U*V), Matrix.mul_one, ← Matrix.mul_assoc (H*A) U V, hAU]
  have hCompress : H*(1-D*Q) = (1-D)*Q := by
    calc
      _ = H*((A-D)*Q) := by rw [Matrix.sub_mul, hQ]
      _ = H*(((1-B)*(1-D))*Q) := by
        congr 2
        unfold A
        noncomm_ring
      _ = _ := by rw [← Matrix.mul_assoc H, ← Matrix.mul_assoc H, hH, Matrix.one_mul]
  have hSmall : 1-V*U = M*(F*(1-D)*Q*G) := by
    calc
      _ = M*(F*H*G)-V*U := by rw [hM]
      _ = M*(F*(H*(1-D*Q))*G) := by
        simp only [U, V, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [hCompress, ← Matrix.mul_assoc F]
  rw [hFactor, Matrix.det_mul, Matrix.det_mul, hdetH, hdetQ, one_mul, one_mul,
    Matrix.det_one_sub_mul_comm, hSmall, Matrix.det_mul]

private theorem det_one_sub_eq_one_of_upperTriangular [LinearOrder J]
    (B : Matrix J J R) (hB : B.IsUpperTriangular) (hdiag : ∀ i, B i i = 0) :
    (1-B).det = 1 := by
  have h : (1-B).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [Matrix.sub_apply, Matrix.one_apply_ne hji.ne', hB hji, sub_zero]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [Matrix.sub_apply, hdiag]

/-- For strictly upper-triangular propagation matrices, the determinant
normalizations in the gap compression identity hold for every diagonal mask. -/
theorem det_eynardMehta_gap_of_upperTriangular [LinearOrder J]
    (B H Q : Matrix J J R) (d : J → R) (F : Matrix ι J R) (G : Matrix J ι R)
    (M : Matrix ι ι R) (hB : B.IsUpperTriangular) (hdiag : ∀ i, B i i = 0)
    (hH : H*(1-B) = 1) (hQ : (1-B*(1-diagonal d))*Q = 1) (hM : M*(F*H*G) = 1) :
    (1-(H*G*M*F*H-(H-1))*diagonal d).det =
      M.det * (F*(1-diagonal d)*Q*G).det := by
  have hDetH : H.det = 1 := by
    simpa only [Matrix.det_mul, det_one_sub_eq_one_of_upperTriangular B hB hdiag, mul_one,
      Matrix.det_one] using congrArg Matrix.det hH
  have hDetQ : (1-B*(1-diagonal d)).det = 1 := by
    rw [show 1-diagonal d = diagonal (fun i ↦ 1-d i) by rw [← diagonal_one, ← diagonal_sub]]
    apply det_one_sub_eq_one_of_upperTriangular
    · intro i j hij
      rw [Matrix.mul_diagonal, hB hij, zero_mul]
    · intro i
      rw [Matrix.mul_diagonal, hdiag, zero_mul]
  exact det_eynardMehta_gap B H Q (diagonal d) F G M hH hQ hM hDetH hDetQ

end HalfSpaceKPZ.Polymer
