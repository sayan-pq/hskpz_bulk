import SixVertexJams.Deletion
import SixVertexJams.ProbeWalk

/-!
# Identifying the deleted path with the geometric probe

A trace records the probe's column at the successive bulk cuts, using the
extra right-hand column for all cuts after the east exit. This is the
finite path `Γℓ` in the deletion bijection, independent of any overshoot
or increments after its exit.
-/

namespace SixVertexJams.Deletion

/-- An east-exiting bulk trace, with the extra column as its terminal state. -/
@[ext] structure Trace (N : ℕ) where
  column : Fin (N + 1) → Fin (N + 1)
  monotone_column : Monotone column
  startsInside : (column 0).val < N
  endsAtRight : column (Fin.last N) = Fin.last N

namespace Trace

def offset {N : ℕ} (T : Trace N) : ℕ := N - ((T.column 0).val + 1)

def walk {N : ℕ} (T : Trace N) : Probe.Walk N where
  displacement k := (T.column k).val - ((T.column 0).val : ℤ)
  start := by simp
  monotone := fun _ _ h => sub_le_sub_right (Int.ofNat_le.mpr (T.monotone_column h)) _

@[simp] theorem shifted_column {N : ℕ} (T : Trace N) (k : Fin (N + 1)) :
    T.walk.column T.offset k = (T.column k).val + (1 : ℤ) := by
  have h := T.startsInside
  unfold Probe.Walk.column Probe.entryColumn offset walk
  dsimp
  omega

end Trace

/-- The original configuration represented by the nonremoved ranks. -/
def Extension.baseConfiguration {N : ℕ} (E : Extension N) : Configuration N :=
  (Configuration.pathCoordinatesEquiv N).symm E.base

theorem pathRows_column_eq {N : ℕ} (σ : Configuration N) (r : Fin N) :
    Probe.outerColumn σ r =
      (Configuration.pathCoordinatesEquiv N σ).column r.succ ⟨0, Nat.succ_pos r.val⟩ :=
  Probe.outerColumn_eq_pathColumn σ r

theorem Extension.base_exit_eq {N : ℕ} (E : Extension N) (r : Fin N) :
    Probe.outerColumn E.baseConfiguration r = E.base.column r.succ ⟨0, Nat.succ_pos r.val⟩ := by
  rw [pathRows_column_eq, Extension.baseConfiguration, Equiv.apply_symm_apply]

/-- If the corner is empty, the deleted outer path starts inside the old grid. -/
def Extension.trace {N : ℕ} (E : Extension N) (h : (E.outer 0).val < N) : Trace N :=
  ⟨E.outer, E.monotone_outer, h, E.last_outer⟩

/-- At an entry tie the old configuration presents a west-to-north turn,
since the previous exit of the old outermost path lies strictly to the west. -/
theorem Extension.base_turn_at_tie {N : ℕ} (E : Extension (N + 1)) (r : Fin (N + 1))
    (hTie : E.outer r.castSucc = (Probe.outerColumn E.baseConfiguration r).castSucc) :
    E.baseConfiguration.val.occupation r (Probe.outerColumn E.baseConfiguration r) =
      Vertex.westToNorth.occupation := by
  let σ := E.baseConfiguration
  let c := Probe.outerColumn σ r
  have hSouth : ∀ j : Fin (N + 1), c ≤ j → σ.val.vertical r.castSucc j = false := by
    cases r using Fin.cases with
    | zero => exact fun j _ => σ.prop.south j
    | succ i =>
      intro j hj
      have hAbove := E.above_exit i.castSucc
      have hColumn : E.base.column i.castSucc.succ ⟨0, Nat.succ_pos i.castSucc.val⟩ =
          Probe.outerColumn σ i.castSucc := (E.base_exit_eq _).symm
      have hTrace : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hColumn, hTrace, hTie] at hAbove
      exact Probe.north_false_of_outerColumn_lt σ i.castSucc j ((show
        Probe.outerColumn σ i.castSucc < c from hAbove).trans_le hj)
  have hWest := Probe.west_true_before_outerColumn σ r c.val
    (fun j hj => hSouth j hj) c le_rfl le_rfl
  have hEast := Probe.horizontal_false_right_of_outerColumn σ r c.succ (Nat.lt_succ_self c.val)
  have hNorth := Probe.north_outerColumn σ r
  change σ.val.vertical r.succ c = true at hNorth
  change σ.val.occupation r c = Vertex.westToNorth.occupation
  simp only [Edges.occupation, hWest, hEast, hSouth c le_rfl, hNorth, Vertex.occupation]

theorem Extension.trace_admissible {n : ℕ} (E : Extension (n + 1))
    (h : (E.outer 0).val < n + 1) :
    Probe.Admissible E.baseConfiguration (E.trace h).walk (E.trace h).offset := by
  apply (Probe.admissible_iff_row_test _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [Trace.shifted_column, Probe.exitPosition, E.base_exit_eq]
    exact_mod_cast add_le_add_left (show
      (E.base.column r.succ ⟨0, Nat.succ_pos r.val⟩).val ≤ (E.outer r.castSucc).val
      from E.above_entry r) 1
  · refine ⟨Fin.last n, ?_⟩
    rw [Trace.shifted_column]
    change ((n + 1 : ℕ) : ℤ) < (E.outer (Fin.last (n + 1))).val + (1 : ℤ)
    rw [E.last_outer]
    simp
  · intro r ht
    rw [Trace.shifted_column, Probe.exitPosition] at ht
    have hTie : E.outer r.castSucc = (Probe.outerColumn E.baseConfiguration r).castSucc := by
      apply Fin.ext
      change (E.outer r.castSucc).val = (Probe.outerColumn E.baseConfiguration r).val
      change ((E.outer r.castSucc).val : ℤ) + 1 =
        (Probe.outerColumn E.baseConfiguration r).val + 1 at ht
      omega
    refine ⟨E.base_turn_at_tie r hTie, ?_⟩
    simp only [Trace.shifted_column]
    change ((E.outer r.castSucc).val : ℤ) + 1 < (E.outer r.succ).val + (1 : ℤ)
    have hAbove := E.above_exit r
    rw [← E.base_exit_eq, hTie] at *
    exact_mod_cast add_lt_add_left (show
      (Probe.outerColumn E.baseConfiguration r).val < (E.outer r.succ).val from hAbove) 1

/-- Old configuration with an admissible geometric probe trace. -/
@[ext] structure AdmissibleTrace (N : ℕ) where
  base : Configuration N
  trace : Trace N
  admissible : Probe.Admissible base trace.walk trace.offset

namespace AdmissibleTrace

/-- Geometry in Definition 2.4 ensures precisely the inequalities needed
for insertion at rank zero. -/
def extension {n : ℕ} (Q : AdmissibleTrace (n + 1)) : Extension (n + 1) where
  base := Configuration.pathCoordinatesEquiv (n + 1) Q.base
  outer := Q.trace.column
  monotone_outer := Q.trace.monotone_column
  last_outer := Q.trace.endsAtRight
  above_entry := fun r => by
    have h := ((Probe.admissible_iff_row_test _ _ _).1 Q.admissible).1 r
    rw [Trace.shifted_column, Probe.exitPosition, pathRows_column_eq] at h
    change ((Configuration.pathCoordinatesEquiv _ Q.base).column r.succ
      ⟨0, Nat.succ_pos r.val⟩).val ≤ (Q.trace.column r.castSucc).val
    exact Int.ofNat_le.mp (le_of_add_le_add_right h)
  above_exit := fun r => by
    have hRows := (Probe.admissible_iff_row_test _ _ _).1 Q.admissible
    have hEntry := hRows.1 r
    have hMono := Q.trace.walk.column_monotone Q.trace.offset (show r.castSucc ≤ r.succ by
      change r.val ≤ r.val+1
      omega)
    have hExit : Probe.exitPosition Q.base r < Q.trace.walk.column Q.trace.offset r.succ := by
      rcases hEntry.lt_or_eq with h | h
      · exact h.trans_le hMono
      · exact h ▸ (hRows.2.2 r h.symm).2
    rw [Trace.shifted_column, Probe.exitPosition, pathRows_column_eq] at hExit
    change ((Configuration.pathCoordinatesEquiv _ Q.base).column r.succ
      ⟨0, Nat.succ_pos r.val⟩).val < (Q.trace.column r.succ).val
    exact Int.ofNat_lt.mp (lt_of_add_lt_add_right hExit)

end AdmissibleTrace

/-- The extension has an empty southeast corner when its new bottom turn
is on the old grid. -/
def EmptyExtension (N : ℕ) := { E : Extension N // (E.outer 0).val < N }

def emptyExtensionEquivAdmissibleTrace (n : ℕ) :
    EmptyExtension (n + 1) ≃ AdmissibleTrace (n + 1) where
  toFun E := ⟨E.val.baseConfiguration, E.val.trace E.prop, E.val.trace_admissible E.prop⟩
  invFun Q := ⟨Q.extension, Q.trace.startsInside⟩
  left_inv E := by
    apply Subtype.ext
    apply Extension.ext
    · exact (Configuration.pathCoordinatesEquiv _).apply_symm_apply _
    · rfl
  right_inv Q := by
    apply AdmissibleTrace.ext
    · exact (Configuration.pathCoordinatesEquiv _).symm_apply_apply _
    · apply Trace.ext
      rfl

theorem outer_bottom_eq {N : ℕ} (σ : Configuration (N + 1)) :
    (configurationEquiv N σ).outer 0 = Probe.outerColumn σ 0 :=
  (pathRows_column_eq σ 0).symm

theorem emptyCorner_iff {N : ℕ} (σ : Configuration (N + 1)) :
    σ.val.occupation 0 (Fin.last N) = Vertex.empty.occupation ↔
      ((configurationEquiv N σ).outer 0).val < N := by
  rw [outer_bottom_eq]
  by_cases hb : Probe.outerColumn σ 0 < Fin.last N
  · exact iff_of_true (BoundaryTransform.occupation_bottom_right _ hb) hb
  · have he : Probe.outerColumn σ 0 = Fin.last N :=
      le_antisymm (Fin.le_last _) (le_of_not_gt hb)
    have hh := BoundaryTransform.occupation_bottom_turn σ
    rw [he] at hh
    rw [hh]
    exact iff_of_false (fun e => (by decide : Vertex.westToNorth ≠ Vertex.empty)
      (Vertex.occupation_injective e)) hb

abbrev EmptyCornerConfiguration (N : ℕ) :=
  { σ : Configuration (N + 1) // σ.val.occupation 0 (Fin.last N) = Vertex.empty.occupation }

/-- The empty-corner case of the insertion–deletion bijection of
Proposition 2.7. -/
def emptyCornerEquivAdmissibleTrace (n : ℕ) :
    EmptyCornerConfiguration (n + 1) ≃ AdmissibleTrace (n + 1) :=
  ((configurationEquiv (n + 1)).subtypeEquiv (fun σ => emptyCorner_iff σ)).trans
    (emptyExtensionEquivAdmissibleTrace n)

end SixVertexJams.Deletion
