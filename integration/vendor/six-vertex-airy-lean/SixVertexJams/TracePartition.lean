import SixVertexJams.TraceLaw

/-!
# Partitioning the walk law by its geometric trace

Every admissible walk determines exactly one trace. For a fixed offset,
the sets of step samples realizing the different admissible traces are
disjoint. All post-exit increments and overshoots disappear from the
occupations on the old grid.
-/

namespace SixVertexJams.Deletion

open scoped BigOperators

namespace Trace

noncomputable instance {N : ℕ} : Fintype (Trace N) := by
  letI : Finite (Trace N) := Finite.of_injective Trace.column fun x y h => Trace.ext h
  exact Fintype.ofFinite (Trace N)

private theorem entrance_shift {N : ℕ} (walk : Probe.Walk N) (l : ℕ) :
    walk.column l 0 = (N : ℤ) - l := by
  simp [Probe.Walk.column, Probe.entryColumn, walk.start]

/-- Clipping at the first column outside the old grid, including all
cuts after the exit. -/
def ofWalk {N : ℕ} (walk : Probe.Walk N) (l : ℕ) (hStart : 1 ≤ walk.column l 0)
    (hExit : ∃ r : Fin N, (N : ℤ) < walk.column l r.succ) : Trace N where
  column k := ⟨(min (walk.column l k) ((N : ℤ) + 1) - 1).toNat, by
    have h := min_le_right (walk.column l k) ((N : ℤ) + 1)
    omega⟩
  monotone_column := by
    intro i j hij
    have hh := min_le_min_right ((N : ℤ) + 1) (walk.column_monotone l hij)
    change ((min (walk.column l i) ((N : ℤ) + 1) - 1).toNat : ℕ) ≤ _
    exact Int.toNat_le_toNat (sub_le_sub_right hh 1)
  startsInside := by
    have h0 := entrance_shift walk l
    change (min (walk.column l 0) ((N : ℤ) + 1) - 1).toNat < N
    rw [h0, min_eq_left (by omega)]
    omega
  endsAtRight := by
    obtain ⟨r, hr⟩ := hExit
    have hh := hr.trans_le (walk.column_monotone l (Fin.le_last r.succ))
    apply Fin.ext
    change (min (walk.column l (Fin.last N)) ((N : ℤ) + 1) - 1).toNat = N
    rw [min_eq_right (by omega)]
    omega

theorem ofWalk_offset {N : ℕ} (walk : Probe.Walk N) (l : ℕ) (hStart hExit) :
    (ofWalk walk l hStart hExit).offset = l := by
  have h0 := entrance_shift walk l
  change N - ((min (walk.column l 0) ((N : ℤ) + 1) - 1).toNat + 1) = l
  rw [h0, min_eq_left (by omega)]
  omega

theorem shifted_ofWalk {N : ℕ} (walk : Probe.Walk N) (l : ℕ) (hStart hExit)
    (k : Fin (N + 1)) :
    let T := ofWalk walk l hStart hExit
    T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1) := by
  dsimp only
  rw [Trace.shifted_column]
  change ((min (walk.column l k) ((N : ℤ) + 1) - 1).toNat : ℤ) + 1 = _
  have hlow := hStart.trans (walk.column_monotone l (Fin.zero_le k))
  have hMin : 1 ≤ min (walk.column l k) ((N : ℤ) + 1) :=
    le_min hlow (by omega)
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- On a bulk vertex the clipped columns and the original columns give
the same four occupation bits. -/
theorem occupation_eq_of_shifted_clip {N : ℕ} (T : Trace N) (walk : Probe.Walk N) (l : ℕ)
    (hClip : ∀ k, T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1))
    (r c : Fin N) :
    T.walk.occupation T.offset r c = walk.occupation l r c := by
  let x : ℤ := c.val + 1
  let M : ℤ := (N : ℤ) + 1
  have hx : x < M := by
    dsimp [x,M]
    have := c.isLt
    omega
  have hlt (v : ℤ) : min v M < x ↔ v < x := by
    simp [not_lt_of_ge hx.le]
  have hle (v : ℤ) : x ≤ min v M ↔ x ≤ v := by
    simp [hx.le]
  have hge (v : ℤ) : min v M ≤ x ↔ v ≤ x := by
    simp [not_le_of_gt hx]
  have hgt (v : ℤ) : x < min v M ↔ x < v := by
    simp [hx]
  have he (v : ℤ) : min v M = x ↔ v = x := by
    rw [le_antisymm_iff, hge, hle, le_antisymm_iff]
  have hi := hClip r.castSucc
  have hj := hClip r.succ
  unfold Probe.Walk.occupation
  rw [hi, hj]
  change Occupation.mk (decide (min _ M < x ∧ x ≤ min _ M)) (decide (min _ M = x))
      (decide (min _ M ≤ x ∧ x < min _ M)) (decide (min _ M = x)) = _
  simp only [hlt, hle, hge, hgt, he, x]

private theorem admissible_conditions {N : ℕ} (σ : Configuration N) (walk : Probe.Walk N) (l : ℕ) :
    Probe.Admissible σ walk l ↔ 1 ≤ walk.column l 0 ∧
      (∃ r : Fin N, (N : ℤ) < walk.column l r.succ) ∧ ∀ r c, Probe.Compatible σ walk l r c :=
  ⟨fun h => ⟨h.entrance, h.exit, h.compatible⟩, fun ⟨h,e,c⟩ => ⟨h,e,c⟩⟩

theorem admissible_iff_of_shifted_clip {N : ℕ} (T : Trace N) (σ : Configuration N)
    (walk : Probe.Walk N) (l : ℕ)
    (hClip : ∀ k, T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1)) :
    Probe.Admissible σ T.walk T.offset ↔ Probe.Admissible σ walk l := by
  have hOcc := T.occupation_eq_of_shifted_clip walk l hClip
  simp only [admissible_conditions, Probe.Compatible, Probe.Contact, hOcc]
  simp_rw [hClip, le_min_iff, lt_min_iff]
  simp

theorem contactSites_eq_of_shifted_clip {N : ℕ} (T : Trace N) (σ : Configuration N)
    (walk : Probe.Walk N) (l : ℕ)
    (hClip : ∀ k, T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1)) :
    Probe.contactSites σ T.walk T.offset = Probe.contactSites σ walk l := by
  unfold Probe.contactSites
  apply Finset.filter_congr
  intro i _
  have he := T.occupation_eq_of_shifted_clip walk l hClip i.1 i.2
  unfold Probe.Contact
  rw [he]

theorem shifted_clip_of_matches {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2))
    (h : T.Matches steps) (k : Fin (N + 1)) :
    T.walk.column T.offset k =
      min ((Probe.Walk.ofSteps fun r => (steps r).val).column T.offset k) ((N : ℤ) + 1) := by
  rw [min_comm, saturatedColumn_eq_walk, h k, Trace.shifted_column]

theorem unique_of_matches {N : ℕ} {T U : Trace N} (steps : Fin N → Fin (N + 2))
    (hOffset : T.offset = U.offset) (hT : T.Matches steps) (hU : U.Matches steps) : T = U := by
  apply Trace.ext
  funext k
  apply Fin.ext
  have ht := T.shifted_clip_of_matches steps hT k
  have hu := U.shifted_clip_of_matches steps hU k
  simp only [Trace.shifted_column] at ht hu
  rw [hOffset] at ht
  rw [← hu] at ht
  omega

theorem ofWalk_matches {N : ℕ} (steps : Fin N → Fin (N + 2)) (l : ℕ)
    (hStart hExit) :
    let T := ofWalk (Probe.Walk.ofSteps fun r => (steps r).val) l hStart hExit
    T.Matches steps := by
  dsimp only
  intro k
  let walk := Probe.Walk.ofSteps fun r => (steps r).val
  let T := ofWalk walk l hStart hExit
  have h1 := Trace.shifted_ofWalk walk l hStart hExit k
  change T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1) at h1
  have hoff : T.offset = l := ofWalk_offset walk l hStart hExit
  rw [← hoff] at h1
  have h2 := T.saturatedColumn_eq_walk steps k
  change min ((N : ℤ) + 1) (walk.column T.offset k) = _ at h2
  rw [min_comm, ← h1, Trace.shifted_column] at h2
  change T.saturatedColumn steps k = (T.column k).val
  omega

end Trace

/-- All traces admissible for a fixed base configuration. -/
abbrev AllowedTrace {N : ℕ} (σ : Configuration N) :=
  { T : Trace N // Probe.Admissible σ T.walk T.offset }

noncomputable instance {N : ℕ} (σ : Configuration N) : Fintype (AllowedTrace σ) :=
  Fintype.ofFinite (AllowedTrace σ)

end SixVertexJams.Deletion
