import SixVertexJams.TraceLaw
import SixVertexJams.DeletionGrid

open scoped BigOperators

namespace SixVertexJams.Deletion.Trace

noncomputable section

/-- The isolated probe vertex is the old-row segment cropped at the added
column, with the one-based probe coordinates. -/
theorem occupation_eq_oldSegment {N : ℕ} (T : Trace N) (r c : Fin N) :
    T.walk.occupation T.offset r c =
      (oldSegmentVertex (T.column r.castSucc) (T.column r.succ) c.castSucc).occupation := by
  rw [oldSegment_occupation (T.monotone_column (Fin.castSucc_le_succ r))]
  unfold Probe.Walk.occupation
  simp only [Trace.shifted_column]
  congr 2 <;> apply propext
  · change ((T.column r.castSucc).val + (1 : ℤ) < c.val + 1 ∧
      (c.val : ℤ) + 1 ≤ (T.column r.succ).val + 1) ↔
      ((T.column r.castSucc).val < c.val ∧ c.val ≤ (T.column r.succ).val)
    omega
  · rw [Fin.ext_iff]
    change ((T.column r.castSucc).val + (1 : ℤ) = c.val + 1) ↔
      (c.val = (T.column r.castSucc).val)
    omega
  · change ((T.column r.castSucc).val + (1 : ℤ) ≤ c.val + 1 ∧
      (c.val : ℤ) + 1 < (T.column r.succ).val + 1) ↔
      ((T.column r.castSucc).val ≤ c.val ∧ c.val < (T.column r.succ).val)
    omega
  · rw [Fin.ext_iff]
    change ((T.column r.succ).val + (1 : ℤ) = c.val + 1) ↔
      (c.val = (T.column r.succ).val)
    omega

/-- The isolated probe weight of one row inside the original grid. -/
def bulkRowWeight {N : ℕ} (T : Trace N) (W : Weights) (r : Fin N) : ℝ :=
  ∏ c : Fin N, (T.walk.occupation T.offset r c).weight W / W.a

private theorem bulkRowWeight_mul_last {N : ℕ} (T : Trace N) (W : Weights) (r : Fin N) :
    T.bulkRowWeight W r *
      Vertex.normalizedWeight W (oldSegmentVertex (T.column r.castSucc) (T.column r.succ) (Fin.last N)) =
      rowWeight W (T.stepSize r) := by
  unfold bulkRowWeight
  simp_rw [T.occupation_eq_oldSegment r]
  change (∏ c : Fin N, Vertex.normalizedWeight W
      (oldSegmentVertex (T.column r.castSucc) (T.column r.succ) c.castSucc)) * _ = _
  rw [← Fin.prod_univ_castSucc (fun c : Fin (N + 1) =>
    Vertex.normalizedWeight W (oldSegmentVertex (T.column r.castSucc) (T.column r.succ) c))]
  exact oldSegment_weight W (T.monotone_column (Fin.castSucc_le_succ r))

private theorem lastVertex_beforeExit {N : ℕ} (T : Trace N) {r : Fin N} (h : r < T.exitRow) :
    oldSegmentVertex (T.column r.castSucc) (T.column r.succ) (Fin.last N) = Vertex.empty := by
  have hExit := T.after_lt_right_of_before h
  have hOrder : (T.column r.castSucc).val ≤ (T.column r.succ).val :=
    T.monotone_column (Fin.castSucc_le_succ r)
  have hEntry : Fin.last N ≠ T.column r.castSucc := by
    intro he
    rw [← he, Fin.val_last] at hOrder
    omega
  have hExitNe : Fin.last N ≠ T.column r.succ := by
    intro he
    rw [← he, Fin.val_last] at hExit
    omega
  simp [oldSegmentVertex, hEntry, hExitNe, not_lt_of_ge (Fin.le_last (T.column r.succ))]

private theorem lastVertex_at_exit {N : ℕ} (T : Trace N) :
    oldSegmentVertex (T.column T.exitRow.castSucc) (T.column T.exitRow.succ) (Fin.last N) =
      Vertex.westToNorth := by
  have hBefore := T.entry_lt_right_at_exit
  have hNe : T.column T.exitRow.castSucc ≠ Fin.last N := by
    intro he
    rw [he, Fin.val_last] at hBefore
    omega
  simp [oldSegmentVertex, T.exitRow_reachesRight, hNe, Ne.symm hNe]

private theorem lastVertex_afterExit {N : ℕ} (T : Trace N) {r : Fin N} (h : T.exitRow < r) :
    T.column r.succ = Fin.last N := by
  apply le_antisymm (Fin.le_last _)
  rw [← T.entry_at_right_of_after h]
  exact T.monotone_column (Fin.castSucc_le_succ r)

/-- Before exit both turns of a positive step lie in the original grid. -/
theorem bulkRowWeight_beforeExit {N : ℕ} (T : Trace N) (W : Weights) {r : Fin N}
    (h : r < T.exitRow) : T.bulkRowWeight W r = rowWeight W (T.stepSize r) := by
  simpa only [lastVertex_beforeExit T h, Vertex.normalizedWeight_empty, mul_one] using
    T.bulkRowWeight_mul_last W r

/-- The exit row retains its first turn and its horizontal straight vertices.
The second turn is in the added column. -/
theorem bulkRowWeight_exit {N : ℕ} (T : Trace N) (W : Weights) :
    T.bulkRowWeight W T.exitRow = W.turnRatio * W.straightRatio ^ T.remaining := by
  have hEntry := T.entry_lt_right_at_exit
  have hSteps : T.stepSize T.exitRow = T.remaining + 1 := by
    unfold stepSize remaining
    rw [T.exitRow_reachesRight, Fin.val_last]
    omega
  have h := T.bulkRowWeight_mul_last W T.exitRow
  rw [lastVertex_at_exit, Vertex.normalizedWeight_westToNorth, hSteps, rowWeight_succ] at h
  apply mul_right_cancel₀ W.turnRatio_pos.ne'
  rw [h]
  ring

/-- After exit every old-grid vertex of the isolated trace is empty. -/
theorem bulkRowWeight_afterExit {N : ℕ} (T : Trace N) (W : Weights) {r : Fin N}
    (hr : T.exitRow < r) : T.bulkRowWeight W r = 1 := by
  have hEntry := T.entry_at_right_of_after hr
  have hExit := T.lastVertex_afterExit hr
  have h := T.bulkRowWeight_mul_last W r
  simp only [hEntry, hExit, oldSegmentVertex, stepSize, Nat.sub_self, rowWeight_zero] at h
  exact mul_right_cancel₀ W.straightRatio_pos.ne' (h.trans (one_mul _).symm)

/-- The actual product of the isolated geometric probe vertices agrees with
the scalar row-product weight of Step 2 in Proposition 2.7. -/
theorem bulkWeight_eq_isolatedWeight {N : ℕ} (T : Trace N) (W : Weights) :
    (∏ i : Fin N × Fin N, (T.walk.occupation T.offset i.1 i.2).weight W / W.a) =
      T.isolatedWeight W := by
  rw [Fintype.prod_prod_type]
  change (∏ r, T.bulkRowWeight W r) = _
  classical
  calc
    _ = (∏ r : Fin N, if r < T.exitRow then rowWeight W (T.stepSize r) else 1) *
        (∏ r : Fin N, if r = T.exitRow then W.turnRatio * W.straightRatio ^ T.remaining else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rcases lt_trichotomy r T.exitRow with h | rfl | h
      · simp [h, ne_of_lt h, bulkRowWeight_beforeExit T W h]
      · simp [bulkRowWeight_exit T W]
      · simp [not_lt_of_gt h, ne_of_gt h, bulkRowWeight_afterExit T W h]
    _ = _ := by rw [← Finset.prod_filter]; simp [beforeExit, isolatedWeight]

end

end SixVertexJams.Deletion.Trace
