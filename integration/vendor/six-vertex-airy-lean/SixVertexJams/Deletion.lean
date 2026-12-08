import SixVertexJams.BoundaryTransform

/-!
# Removing the outermost path

Deletion is performed in the staggered coordinates of the manuscript.
Rows of the original grid are shifted up by one. Rank zero of the enlarged
grid is removed, and every other rank is shifted down by one. The largest
column of the enlarged grid cannot occur at a positive rank.
-/

namespace SixVertexJams.Deletion

/-- Coordinate data for the old configuration and the new outermost path.
The first value of `outer` is its turn column in the added bottom row.
Its final value is the added east column. -/
@[ext] structure Extension (N : ℕ) where
  base : PathCoordinates N
  outer : Fin (N + 1) → Fin (N + 1)
  monotone_outer : Monotone outer
  last_outer : outer (Fin.last N) = Fin.last N
  above_exit : ∀ r : Fin N,
    (base.column r.succ ⟨0, Nat.succ_pos r.val⟩).castSucc < outer r.succ
  above_entry : ∀ r : Fin N,
    (base.column r.succ ⟨0, Nat.succ_pos r.val⟩).castSucc ≤ outer r.castSucc

namespace Extension

/-- At any nonempty cut the inserted path is rank zero. -/
def insertedColumn {N : ℕ} (P : Extension N) :
    (k : Fin (N + 2)) → Fin k.val → Fin (N + 1) :=
  Fin.cases Fin.elim0 (fun k => Fin.cons (P.outer k) (fun j => (P.base.column k j).castSucc))

@[simp] theorem insertedColumn_zeroRank {N : ℕ} (P : Extension N) (k : Fin (N + 1)) :
    P.insertedColumn k.succ ⟨0, Nat.succ_pos k.val⟩ = P.outer k := rfl

@[simp] theorem insertedColumn_succRank {N : ℕ} (P : Extension N) (k : Fin (N + 1))
    (j : Fin k.val) :
    P.insertedColumn k.succ j.succ = (P.base.column k j).castSucc := rfl

/-- Any old rank in the raised row is strictly west of the new outer exit. -/
theorem base_col_lt_outer {N : ℕ} (P : Extension N) (r : Fin N) (j : Fin r.succ.val) :
    (P.base.column r.succ j).castSucc < P.outer r.succ := by
  apply lt_of_le_of_lt _ (P.above_exit r)
  exact (P.base.strictAnti_column r.succ).antitone (Nat.zero_le j.val)

theorem insertedColumn_strictAnti {N : ℕ} (P : Extension N) (k : Fin (N + 2)) :
    StrictAnti (P.insertedColumn k) := by
  cases k using Fin.cases with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ k =>
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j =>
        cases k using Fin.cases with
        | zero => exact Fin.elim0 j
        | succ r => exact P.base_col_lt_outer r j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
      | succ j => exact P.base.strictAnti_column k (Fin.succ_lt_succ_iff.mp h)

theorem insertedColumn_stagger {N : ℕ} (P : Extension N) (r : Fin (N + 1)) (j : Fin r.val) :
    P.insertedColumn r.succ j.succ ≤ P.insertedColumn r.castSucc j ∧
    P.insertedColumn r.castSucc j ≤ P.insertedColumn r.succ j.castSucc := by
  cases r using Fin.cases with
  | zero => exact Fin.elim0 j
  | succ r =>
    cases j using Fin.cases with
    | zero =>
      exact ⟨P.above_entry r, P.monotone_outer (show r.castSucc ≤ r.succ by
        change r.val ≤ r.val + 1
        omega)⟩
    | succ j => exact P.base.stagger r j

/-- Insert the new path, reconstituting the enlarged monotone triangle. -/
def insert {N : ℕ} (P : Extension N) : PathCoordinates (N + 1) :=
  ⟨P.insertedColumn, P.insertedColumn_strictAnti, P.insertedColumn_stagger⟩

end Extension

/-- Positions of the nonremoved ranks, restricted to the old columns. -/
def deletedColumn {N : ℕ} (P : PathCoordinates (N + 1)) (k : Fin (N + 1))
    (j : Fin k.val) : Fin N :=
  ⟨(P.column k.succ j.succ).val, by
    let z : Fin k.succ.val := ⟨0, Nat.succ_pos k.val⟩
    have h := P.strictAnti_column k.succ (show z < j.succ from Nat.zero_lt_succ j.val)
    change (P.column k.succ j.succ).val < (P.column k.succ z).val at h
    have hg := (P.column k.succ z).isLt
    omega⟩

def deleteBase {N : ℕ} (P : PathCoordinates (N + 1)) : PathCoordinates N where
  column := deletedColumn P
  strictAnti_column := fun k _ _ h => P.strictAnti_column k.succ (Fin.succ_lt_succ_iff.mpr h)
  stagger := fun r j => P.stagger r.succ j.succ

/-- The outer trace at each cut opposite the old grid, including the
bottom cut after the added first row. -/
def outerTrace {N : ℕ} (P : PathCoordinates (N + 1)) (r : Fin (N + 1)) : Fin (N + 1) :=
  P.column r.succ ⟨0, Nat.succ_pos r.val⟩

theorem outerTrace_monotone {N : ℕ} (P : PathCoordinates (N + 1)) : Monotone (outerTrace P) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro r
  exact (P.stagger r.succ ⟨0, Nat.succ_pos r.val⟩).2

theorem outerTrace_last {N : ℕ} (P : PathCoordinates (N + 1)) :
    outerTrace P (Fin.last N) = Fin.last N := by
  have h := P.pathRows.pathColumn_last (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
  change P.pathRows.pathCoordinates.column (Fin.last (N + 1)) ⟨0, _⟩ = _ at h
  rw [PathCoordinates.pathRows_pathCoordinates] at h
  exact h

/-- Split a configuration into the original grid and the outermost trace. -/
def delete {N : ℕ} (P : PathCoordinates (N + 1)) : Extension N where
  base := deleteBase P
  outer := outerTrace P
  monotone_outer := outerTrace_monotone P
  last_outer := outerTrace_last P
  above_exit := fun r => by
    let j : Fin r.succ.val := ⟨0, Nat.succ_pos r.val⟩
    let z : Fin r.succ.succ.val := ⟨0, Nat.succ_pos r.succ.val⟩
    exact P.strictAnti_column r.succ.succ (show z < j.succ from Nat.zero_lt_succ j.val)
  above_entry := fun r => (P.stagger r.succ ⟨0, Nat.succ_pos r.val⟩).1

@[simp] theorem delete_insert {N : ℕ} (P : Extension N) : delete P.insert = P := by
  apply Extension.ext
  · apply PathCoordinates.ext
    funext k j
    apply Fin.ext
    rfl
  · funext r
    rfl

@[simp] theorem insert_delete {N : ℕ} (P : PathCoordinates (N + 1)) :
    (delete P).insert = P := by
  apply PathCoordinates.ext
  funext k j
  cases k using Fin.cases with
  | zero => exact Fin.elim0 j
  | succ k =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => apply Fin.ext; rfl

/-- The bijection between the enlarged grid and the old path coordinates
together with the added noncrossing outermost path. -/
def coordinatesEquiv (N : ℕ) : PathCoordinates (N + 1) ≃ Extension N where
  toFun := delete
  invFun := Extension.insert
  left_inv := insert_delete
  right_inv := delete_insert

def configurationEquiv (N : ℕ) : Configuration (N + 1) ≃ Extension N :=
  (Configuration.pathCoordinatesEquiv (N + 1)).trans (coordinatesEquiv N)

end SixVertexJams.Deletion
