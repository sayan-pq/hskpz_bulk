module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorTransfer
import Mathlib.Data.Fin.Rev

/-! # Rotation preserves the full rectangular geometric RSK shape -/

public section

open Finset

namespace HalfSpaceKPZ.Polymer

private def reverseTransfer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.transpose.submatrix Fin.rev Fin.rev

private theorem reverseTransfer_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    reverseTransfer (A*B) = reverseTransfer B * reverseTransfer A := by
  unfold reverseTransfer
  rw [Matrix.transpose_mul]
  exact (Matrix.submatrix_mul_equiv B.transpose A.transpose Fin.rev Fin.revPerm Fin.rev).symm

private theorem reverseTransfer_one (n : ℕ) : reverseTransfer (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  unfold reverseTransfer
  rw [Matrix.transpose_one]
  exact Matrix.submatrix_one_equiv Fin.revPerm

private theorem stripRowTransfer_reverse {n : ℕ} (w : Fin n → ℝ) :
    stripRowTransfer (w ∘ Fin.rev) = reverseTransfer (stripRowTransfer w) := by
  ext i j
  change stripRowTransfer (w ∘ Fin.rev) i j = stripRowTransfer w j.rev i.rev
  unfold stripRowTransfer
  by_cases h : i ≤ j
  · rw [ite_eq_left h, ite_eq_left (Fin.rev_le_rev.mpr h)]
    exact prod_equiv Fin.revPerm (fun p ↦ by simp [mem_Icc,and_comm]) (by simp)
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Fin.rev_le_rev.mp h'))]

private theorem stripTransfer_reverse {n : ℕ} (rows : List (Fin n → ℝ)) :
    stripTransfer (rows.reverse.map (fun w ↦ w ∘ Fin.rev)) = reverseTransfer (stripTransfer rows) := by
  induction rows with
  | nil => exact (reverseTransfer_one n).symm
  | cons w rows ih =>
    rw [List.reverse_cons, List.map_append, stripTransfer_append, ih]
    simp only [List.map_cons,List.map_nil,stripTransfer,List.prod_cons,List.prod_nil,mul_one]
    rw [reverseTransfer_mul, stripRowTransfer_reverse]

private theorem full_flag_reverseTransfer {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixFlagData (reverseTransfer A) ⟨k,by omega⟩ (Fin.last n) =
      matrixFlagData A ⟨k,by omega⟩ (Fin.last n) := by
  let R (i : Fin k) : Fin n := ⟨i.val,by omega⟩
  let C (i : Fin k) : Fin n := ⟨n-k+i.val,by omega⟩
  have hR (i : Fin k) : (R i).rev = C i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev,R,C]
    omega
  have hC (i : Fin k) : (C i).rev = R i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev,R,C]
    omega
  unfold matrixFlagData
  rw [dite_eq_left (by simpa using hk), dite_eq_left (by simpa using hk)]
  change ((reverseTransfer A).submatrix R C).det = (A.submatrix R C).det
  have hm : (reverseTransfer A).submatrix R C =
      ((A.submatrix R C).transpose).submatrix Fin.rev Fin.rev := by
    ext i j
    change A (C j).rev (R i).rev = A (R j.rev) (C i.rev)
    rw [hC,hR]
  rw [hm]
  exact (Matrix.det_submatrix_equiv_self Fin.revPerm (A.submatrix R C).transpose).trans (Matrix.det_transpose _)

/-- Rotate the independent input weights by 180 degrees. -/
@[expose] def towerRotateRectangle {m n : ℕ} (w : GRSKRectangle m n) : GRSKRectangle m n :=
  fun p ↦ w (p.1.rev,p.2.rev)

private theorem grskRows_towerRotateRectangle {m n : ℕ} (w : GRSKRectangle m n) :
    grskRows (towerRotateRectangle w) (le_refl m) =
      (grskRows w (le_refl m)).reverse.map (fun u ↦ u ∘ Fin.rev) := by
  unfold grskRows
  simp only [Fin.castLE_rfl,id_eq]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_reverse,List.getElem_ofFn]
  funext c
  simp only [towerRotateRectangle,Function.comp_apply]
  congr 2
  refine Prod.ext (Fin.ext ?_) rfl
  simp only [Fin.val_rev,List.length_ofFn]
  omega

/-- Every full-width Greene product is unchanged by 180-degree input
rotation. Both the path directions and the endpoint lists reverse. -/
theorem grskDiagonalProduct_towerRotateRectangle {m n k : ℕ}
    (w : GRSKRectangle (m+1) (n+1)) (hk : k ≤ min (m+1) (n+1)) :
    grskDiagonalProduct (geometricRSKRectangle (m+1) (n+1) (towerRotateRectangle w))
      (Fin.last m) (Fin.last n) k =
    grskDiagonalProduct (geometricRSKRectangle (m+1) (n+1) w) (Fin.last m) (Fin.last n) k := by
  simp only [← grskPrefix_last]
  change grskPrefixProduct (towerRotateRectangle w) (Fin.last m, Fin.last n) k =
    grskPrefixProduct w (Fin.last m, Fin.last n) k
  have hk' : k ≤ min (Fin.last m).val (Fin.last n).val + 1 := by
    simp only [Fin.val_last]
    omega
  simp only [grskPrefixProduct_eq_grskFlag _ _ _ hk', grskFlag, Fin.val_last,
    grskRows_towerRotateRectangle]
  have hFlag (rows : List (Fin (n+1) → ℝ)) : stripFlagMinor rows k (n+1) =
      matrixFlagData (stripTransfer rows) (⟨k,by omega⟩ : Fin (n+2)) (Fin.last (n+1)) :=
    (matrixFlagData_stripTransfer rows ⟨k,by omega⟩ (Fin.last (n+1))).symm
  simp_rw [hFlag]
  rw [stripTransfer_reverse]
  exact full_flag_reverseTransfer (le_min_iff.mp hk).2 _

end HalfSpaceKPZ.Polymer
