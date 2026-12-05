module

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals

/-! # Determinant of the Barnes companion matrix -/

public section

open Finset Matrix

namespace HalfSpaceKPZ.Polymer

/-- A companion matrix with superdiagonal one and last row given by the
negated coefficients of a monic polynomial. -/
@[expose] def whittakerBarnesCompanionMatrix {R : Type*} [CommRing R] {n : ℕ} (c : Fin (n+1) → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j ↦ if i = Fin.last n then -c j else if j.val = i.val+1 then 1 else 0

/-- The characteristic determinant is the monic polynomial evaluated at
`z`. This uses a column operation and is valid at every `z`. -/
theorem det_diagonal_sub_whittakerBarnesCompanionMatrix {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin (n+1) → R) (z : R) :
    (Matrix.diagonal (fun _ : Fin (n+1) ↦ z)-whittakerBarnesCompanionMatrix c).det =
      z^(n+1)+∑ i, c i*z^i.val := by
  let A := Matrix.diagonal (fun _ : Fin (n+1) ↦ z)-whittakerBarnesCompanionMatrix c
  let d (i : Fin (n+1)) := z^i.val
  let B := A.updateCol 0 (fun k ↦ ∑ i, d i • A k i)
  have hDet : B.det = A.det := by
    simpa only [B,d,Fin.val_zero,pow_zero,one_smul] using Matrix.det_updateCol_sum A 0 d
  have hDiag (i : Fin (n+1)) : (∑ j, d j*(if i = j then z else 0)) = d i*z := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [hne.symm]
    · simp
  have hRow (i : Fin (n+1)) (hi : i ≠ Fin.last n) : B i 0 = 0 := by
    let j : Fin (n+1) := ⟨i.val+1,by
      have hne : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      have hlt := i.isLt
      omega⟩
    have hStep : (∑ p, d p*(if p.val = i.val+1 then 1 else 0)) = d j := by
      rw [sum_eq_single j]
      · simp [j]
      · intro p _ hp
        have hne : p.val ≠ i.val+1 := fun h ↦ hp (Fin.ext h)
        simp [hne]
      · simp
    change ∑ p, d p * A i p = 0
    simp only [A,Matrix.sub_apply,Matrix.diagonal_apply,whittakerBarnesCompanionMatrix,Matrix.of_apply,
      ite_eq_right hi,mul_sub,Finset.sum_sub_distrib,hDiag,hStep,d,j,pow_succ,sub_self]
  have hLast : B (Fin.last n) 0 = z^(n+1)+∑ i, c i*z^i.val := by
    change ∑ p, d p * A (Fin.last n) p = _
    simp only [A,Matrix.sub_apply,Matrix.diagonal_apply,whittakerBarnesCompanionMatrix,Matrix.of_apply,
      ite_true,sub_neg_eq_add,mul_add,Finset.sum_add_distrib,hDiag,d,Fin.val_last,pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let D := B.submatrix (Fin.last n).succAbove Fin.succ
  have hD (i j : Fin n) : D i j = A i.castSucc j.succ := by
    simp only [D,Matrix.submatrix_apply,Fin.succAbove_last,B,Matrix.updateCol_apply,
      Fin.succ_ne_zero,ite_false]
  have hTri : D.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [hD]
    have h₁ : i.castSucc ≠ j.succ := fun h ↦ by
      have hh := congrArg Fin.val h
      change i.val = j.val+1 at hh
      omega
    have h₂ : j.succ.val ≠ i.castSucc.val+1 := by
      simp only [Fin.val_succ,Fin.val_castSucc]
      omega
    simp only [A,Matrix.sub_apply,Matrix.diagonal_apply,whittakerBarnesCompanionMatrix,Matrix.of_apply,
      ite_eq_right h₁,ite_eq_right (Fin.castSucc_ne_last i),ite_eq_right h₂,sub_zero]
  have hDia (i : Fin n) : D i i = -1 := by
    rw [hD]
    have h₁ : i.castSucc ≠ i.succ := fun h ↦ by
      have hh := congrArg Fin.val h
      change i.val = i.val+1 at hh
      omega
    simp only [A,Matrix.sub_apply,Matrix.diagonal_apply,whittakerBarnesCompanionMatrix,Matrix.of_apply,
      ite_eq_right h₁,ite_eq_right (Fin.castSucc_ne_last i),Fin.val_castSucc,Fin.val_succ,ite_true,zero_sub]
  have hDdet : D.det = (-1:R)^n := by
    simp only [Matrix.det_of_isLowerTriangular D hTri,hDia,Finset.prod_const,card_univ,Fintype.card_fin]
  change A.det = _
  rw [← hDet,Matrix.det_succ_column_zero,Finset.sum_eq_single (Fin.last n)]
  · change (-1:R)^n * B (Fin.last n) 0 * D.det = _
    rw [hLast,hDdet,mul_right_comm,← pow_add]
    rw [show n+n=2*n by omega,pow_mul]
    norm_num
  · intro i _ hi
    rw [hRow i hi,mul_zero,zero_mul]
  · simp

end HalfSpaceKPZ.Polymer
