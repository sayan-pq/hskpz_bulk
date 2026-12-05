module

public import HalfSpaceKPZ.Polymer.TowerRectangleTransfer
public import HalfSpaceKPZ.Polymer.TowerRectangleRotation

/-! # Recovering the separator shape from either crossing transfer -/

public section

open MeasureTheory Finset

namespace HalfSpaceKPZ.Polymer

/-- The common shape is the southeast diagonal of the log gRSK output. -/
@[expose] noncomputable def towerRectangleShape {m n : ℕ}
    (w : GRSKRectangle (m+1) (n+1)) : TowerRectangleDiagonal m n → ℝ :=
  (towerRectangleCoordinates m n (logArray (geometricRSKRectangle _ _ w))).1

private theorem distance_le {m n : ℕ} (p : TowerRectangleDiagonal m n) :
    m-p.val.1.val ≤ min m n := by
  have h := p.property
  omega

private theorem transferFlag_eq_diagonalProduct {m n k : ℕ} (w : GRSKRectangle (m+1) (n+1))
    (hk : k ≤ min m n+1) :
    matrixFlagData (stripTransfer (grskRows w le_rfl)) ⟨k,by omega⟩ (Fin.last (n+1)) =
      grskDiagonalProduct (geometricRSKRectangle _ _ w) (Fin.last m) (Fin.last n) k := by
  have h := grskPrefixProduct_eq_grskFlag w (Fin.last m) (Fin.last n) (by simpa only [Fin.val_last] using hk)
  rw [matrixFlagData_stripTransfer, ← grskPrefix_last]
  change _ = grskPrefixProduct w (Fin.last m,Fin.last n) k
  rw [h]
  rfl

private theorem prod_ratio {m n : ℕ} (T : GRSKRectangle (m+1) (n+1)) (p : TowerRectangleDiagonal m n) :
    Real.log (grskDiagonalProduct T (Fin.last m) (Fin.last n) (m-p.val.1.val+1)) -
        Real.log (grskDiagonalProduct T (Fin.last m) (Fin.last n) (m-p.val.1.val)) =
      Real.log (T p.val).val := by
  let r := m-p.val.1.val
  have hq : grskDiagonalCell (Fin.last m) (Fin.last n) r = p.val := by
    have h := p.property
    apply Prod.ext <;> apply Fin.ext <;> dsimp [grskDiagonalCell,r] <;> omega
  change Real.log (grskDiagonalProduct T (Fin.last m) (Fin.last n) (r+1)) -
    Real.log (grskDiagonalProduct T (Fin.last m) (Fin.last n) r) = _
  have hpos : 0 < grskDiagonalProduct T (Fin.last m) (Fin.last n) r :=
    prod_pos fun _ _ ↦ Subtype.property _
  rw [show grskDiagonalProduct T (Fin.last m) (Fin.last n) (r+1) =
      grskDiagonalProduct T (Fin.last m) (Fin.last n) r * (T p.val).val by
    simp only [grskDiagonalProduct,prod_range_succ,hq], Real.log_mul hpos.ne' (T p.val).property.ne', add_sub_cancel_left]

/-- The logarithms of successive Greene products recover each diagonal
coordinate from the vertical crossing matrix. -/
@[expose] noncomputable def towerShapeFromVertical {m n : ℕ}
    (A : Fin (n+1) → Fin (n+1) → ℝ) (p : TowerRectangleDiagonal m n) : ℝ :=
  let r := m-p.val.1.val
  Real.log (matrixFlagData (Matrix.of A) ⟨r+1,by have := distance_le p; omega⟩ (Fin.last (n+1))) -
    Real.log (matrixFlagData (Matrix.of A) ⟨r,by have := distance_le p; omega⟩ (Fin.last (n+1)))

theorem measurable_towerShapeFromVertical (m n : ℕ) : Measurable (towerShapeFromVertical (m := m) (n := n)) := by
  refine Measurable.of_eval fun p ↦ ?_
  unfold towerShapeFromVertical
  exact (continuous_towerMatrixFlagData _ _).measurable.log.sub (continuous_towerMatrixFlagData _ _).measurable.log

theorem towerShapeFromVertical_eq {m n : ℕ} (w : GRSKRectangle (m+1) (n+1)) :
    towerShapeFromVertical (m := m) (stripTransfer (grskRows w le_rfl)) = towerRectangleShape w := by
  funext p
  rw [towerRectangleShape,towerRectangleCoordinates_diagonal]
  change Real.log (matrixFlagData (stripTransfer (grskRows w le_rfl)) ⟨m-p.val.1.val+1,?_⟩ (Fin.last (n+1))) -
      Real.log (matrixFlagData (stripTransfer (grskRows w le_rfl)) ⟨m-p.val.1.val,?_⟩ (Fin.last (n+1))) = _
  · rw [transferFlag_eq_diagonalProduct w (by have := distance_le p; omega),
      transferFlag_eq_diagonalProduct w (by have := distance_le p; omega)]
    exact prod_ratio _ p

/-- The full shape is invariant under reversal of both lattice axes. -/
theorem towerRectangleShape_rotate {m n : ℕ} (w : GRSKRectangle (m+1) (n+1)) :
    towerRectangleShape (towerRotateRectangle w) = towerRectangleShape w := by
  funext p
  simp only [towerRectangleShape,towerRectangleCoordinates_diagonal]
  change Real.log ((geometricRSKRectangle _ _ (towerRotateRectangle w)) p.val).val =
    Real.log ((geometricRSKRectangle _ _ w) p.val).val
  rw [← prod_ratio _ p, ← prod_ratio _ p,
    grskDiagonalProduct_towerRotateRectangle w (by have := distance_le p; omega),
    grskDiagonalProduct_towerRotateRectangle w (by have := distance_le p; omega)]

/-- Either pair of opposite edges gives the same shape. -/
theorem towerShapeFromVertical_transpose_eq {m n : ℕ} (w : GRSKRectangle (m+1) (n+1)) :
    ∀ p : TowerRectangleDiagonal m n,
      towerShapeFromVertical (m := n) (stripTransfer (grskRows (grskTranspose w) le_rfl))
        ⟨p.val.swap,p.property.symm⟩ = towerRectangleShape w p := by
  intro p
  rw [towerShapeFromVertical_eq]
  simp only [towerRectangleShape,towerRectangleCoordinates_diagonal,← geometricRSKRectangle_transpose]
  rfl

end HalfSpaceKPZ.Polymer
