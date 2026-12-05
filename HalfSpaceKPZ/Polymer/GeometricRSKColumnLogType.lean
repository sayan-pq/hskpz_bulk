module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorLaw

/-! # The total logarithmic type of a square gRSK pattern -/

public section

namespace HalfSpaceKPZ.Polymer

private theorem grskDiagonalProduct_pos {m n : ℕ} (T : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) (k : ℕ) : 0 < grskDiagonalProduct T i j k :=
  Finset.prod_pos fun _ _ ↦ (T _).property

/-- The column-type ratios telescope to the product of the shared diagonal,
independently of the strict triangular coordinates. -/
theorem grskColumnLogType_eq_sum_diag {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) :
    grskColumnLogType T = ∑ i : Fin (n+1), Real.log (T (i,i)).val := by
  let P (j : Fin (n+1)) := Real.log (grskDiagonalProduct T (Fin.last n) j (min n j.val+1))
  have h0 : Real.log (grskColumnType T 0) = P 0 := by
    rw [grskColumnType,ite_eq_left (show (0 : Fin (n+1)).val = 0 from rfl),div_one]
  have hs (j : Fin n) : Real.log (grskColumnType T j.succ) = P j.succ-P j.castSucc := by
    have hPrev : previousIndex j.succ = j.castSucc := Fin.ext (by simp [previousIndex])
    rw [grskColumnType,ite_eq_right (show (j.succ).val ≠ 0 from Nat.succ_ne_zero _),Real.log_div
      (grskDiagonalProduct_pos T _ _ _).ne' (grskDiagonalProduct_pos T _ _ _).ne',hPrev]
  have he : grskColumnLogType T = P (Fin.last n) := by
    rw [grskColumnLogType,Fin.sum_univ_succ,h0]
    simp_rw [hs,Finset.sum_sub_distrib]
    have hsum := (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
    linarith
  rw [he]
  unfold P
  simp only [Fin.val_last,min_self,grskDiagonalProduct,Real.log_prod (fun _ _ ↦ (T _).property.ne')]
  rw [← Fin.sum_univ_eq_sum_range _ (n+1)]
  have hDiag (i : Fin (n+1)) : grskDiagonalCell (Fin.last n) (Fin.last n) i.val = (i.rev,i.rev) := by
    apply Prod.ext <;> apply Fin.ext <;> simp [grskDiagonalCell,Fin.val_rev]
  simp_rw [hDiag]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)

end HalfSpaceKPZ.Polymer
