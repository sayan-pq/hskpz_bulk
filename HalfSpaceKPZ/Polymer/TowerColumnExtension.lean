module

public import HalfSpaceKPZ.Polymer.TowerRectangleGluing
import Mathlib.Data.List.OfFn

/-! # A one-column extension uses the horizontal crossing transfer -/

public section

namespace HalfSpaceKPZ.Polymer

/-- Add a column to the right of a rectangle. -/
@[expose] def towerAppendColumn {m n : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) : GRSKRectangle (m+1) (n+2) :=
  fun p ↦ Fin.lastCases (v p.1) (fun j ↦ W (p.1,j)) p.2

/-- Add a column to the left of a rectangle. -/
@[expose] def towerPrependColumn {m n : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) : GRSKRectangle (m+1) (n+2) :=
  fun p ↦ Fin.cases (v p.1) (fun j ↦ W (p.1,j)) p.2

theorem stripTransfer_towerAppendColumn {m n : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) :
    stripTransfer (grskRows (grskTranspose (towerAppendColumn W v)) le_rfl) =
      stripTransfer (grskRows (grskTranspose W) le_rfl) * stripRowTransfer (fun i ↦ (v i).val) := by
  have h : grskRows (grskTranspose (towerAppendColumn W v)) le_rfl =
      grskRows (grskTranspose W) le_rfl ++ [fun i ↦ (v i).val] := by
    unfold grskRows
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [towerAppendColumn,grskTranspose,Prod.swap_prod_mk,Fin.castLE_rfl,id_eq,
      Fin.lastCases_castSucc,Fin.lastCases_last]
  rw [h,stripTransfer_append]
  simp [stripTransfer]

theorem stripTransfer_towerPrependColumn {m n : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) :
    stripTransfer (grskRows (grskTranspose (towerPrependColumn W v)) le_rfl) =
      stripRowTransfer (fun i ↦ (v i).val) * stripTransfer (grskRows (grskTranspose W) le_rfl) := by
  have h : grskRows (grskTranspose (towerPrependColumn W v)) le_rfl =
      (fun i ↦ (v i).val) :: grskRows (grskTranspose W) le_rfl := by
    unfold grskRows
    rw [List.ofFn_succ]
    simp only [towerPrependColumn,grskTranspose,Prod.swap_prod_mk,Fin.castLE_rfl,id_eq,
      Fin.cases_succ,Fin.cases_zero]
  rw [h]
  rfl

/-- Rotation exchanges the two locations of the extra column. -/
theorem towerRotateRectangle_appendColumn {m n : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) :
    towerRotateRectangle (towerAppendColumn W v) =
      towerPrependColumn (towerRotateRectangle W) (v ∘ Fin.rev) := by
  funext p
  rcases p with ⟨i,j⟩
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have h : (0 : Fin (n+2)).rev = Fin.last (n+1) := by
      apply Fin.ext
      simp
    simp only [towerRotateRectangle,towerAppendColumn,towerPrependColumn,
      h,Fin.lastCases_last,Fin.cases_zero,Function.comp_apply]
  · simp only [towerRotateRectangle,towerAppendColumn,towerPrependColumn,
      Fin.rev_succ,Fin.lastCases_castSucc,Fin.cases_succ]

end HalfSpaceKPZ.Polymer
