module

public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip
public import HalfSpaceKPZ.Polymer.TowerRectangleShape

/-! # Concatenating rectangles and restricting a crossing interval -/

public section

namespace HalfSpaceKPZ.Polymer

/-- Append the row block `V` above the row block `W`. -/
@[expose] def towerConcatRows {a b c : ℕ} (W : GRSKRectangle a c)
    (V : GRSKRectangle b c) : GRSKRectangle (a+b) c :=
  fun p ↦ Fin.addCases (fun i ↦ W (i,p.2)) (fun j ↦ V (j,p.2)) p.1

/-- Restrict the column coordinates to one contiguous subinterval. -/
@[expose] def towerRestrictColumns {m n k : ℕ} (W : GRSKRectangle m n) (offset : ℕ)
    (h : offset + k ≤ n) : GRSKRectangle m k :=
  fun p ↦ W (p.1,stripColumnInterval offset h p.2)

theorem stripTransfer_towerRestrictColumns {m n k : ℕ} (W : GRSKRectangle m n) (offset : ℕ)
    (h : offset + k ≤ n) :
    stripTransfer (grskRows (towerRestrictColumns W offset h) le_rfl) =
      (stripTransfer (grskRows W le_rfl)).submatrix (stripColumnInterval offset h) (stripColumnInterval offset h) := by
  rw [stripTransfer_submatrix _ (stripColumnInterval_range_convex h)]
  congr 1
  unfold grskRows
  simp only [List.map_ofFn,towerRestrictColumns]
  rfl

/-- The shape of a full-height subrectangle depends on the corresponding
interval of the original vertical transfer. -/
theorem towerRectangleShape_towerRestrictColumns {m n k : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (offset : ℕ) (h : offset+(k+1) ≤ n+1) :
    towerRectangleShape (towerRestrictColumns W offset h) = towerShapeFromVertical (m := m)
      ((stripTransfer (grskRows W le_rfl)).submatrix (stripColumnInterval offset h) (stripColumnInterval offset h)) := by
  rw [← stripTransfer_towerRestrictColumns,towerShapeFromVertical_eq]

end HalfSpaceKPZ.Polymer
