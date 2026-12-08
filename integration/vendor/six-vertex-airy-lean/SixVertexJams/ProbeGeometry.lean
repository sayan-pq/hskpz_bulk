import SixVertexJams.Paths
import SixVertexJams.Probe

/-!
# The geometric probe and its rejection threshold

An occupied column is numbered from one, as in Definition 2.4. A cut is
indexed by the number of rows below it. The probe is represented up to its
exit by its edge occupations at grid vertices.
-/

namespace SixVertexJams.Probe

open scoped BigOperators

/-- The exiting vertical edges of the configuration in a given row. -/
def exitColumns {N : ℕ} (σ : Configuration N) (r : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun c => σ.val.vertical r.succ c = true

theorem exitColumns_nonempty {N : ℕ} (σ : Configuration N) (r : Fin N) :
    (exitColumns σ r).Nonempty := by
  by_contra! h
  have hv (c : Fin N) : σ.val.vertical r.succ c = false := by
    cases hc : σ.val.vertical r.succ c
    · rfl
    · have hm : c ∈ exitColumns σ r := by simp [exitColumns, hc]
      rw [h] at hm
      exact False.elim (Finset.notMem_empty c hm)
  have hc := σ.prop.verticalCount_eq r.succ
  simp [Edges.verticalCount, hv, Bool.toNat, Fin.val_succ] at hc
  omega

/-- The north edge of the outermost path in this row is the rightmost
occupied north edge. -/
def outerColumn {N : ℕ} (σ : Configuration N) (r : Fin N) : Fin N :=
  (exitColumns σ r).max' (exitColumns_nonempty σ r)

theorem outerColumn_eq_pathColumn {N : ℕ} (σ : Configuration N) (r : Fin N) :
    outerColumn σ r = σ.pathRows.outermostColumn r := by
  unfold PathRows.outermostColumn PathRows.pathColumn PathRows.ascendingColumn
  have hLast : (⟨0, Nat.succ_pos r.val⟩ : Fin r.succ.val).rev =
      ⟨r.succ.val - 1, Nat.sub_lt (Nat.succ_pos r.val) (by decide)⟩ := by
    apply Fin.ext
    simp
  rw [hLast]
  exact (Finset.orderEmbOfFin_last (k := r.succ.val) (σ.pathRows.rowCard r.succ)
    (Nat.succ_pos r.val)).symm

@[simp] theorem north_outerColumn {N : ℕ} (σ : Configuration N) (r : Fin N) :
    σ.val.vertical r.succ (outerColumn σ r) = true := by
  have hm := Finset.max'_mem (exitColumns σ r) (exitColumns_nonempty σ r)
  exact (Finset.mem_filter.mp hm).2

theorem north_false_of_outerColumn_lt {N : ℕ} (σ : Configuration N) (r c : Fin N)
    (hc : outerColumn σ r < c) : σ.val.vertical r.succ c = false := by
  cases hb : σ.val.vertical r.succ c
  · rfl
  · have hm : c ∈ exitColumns σ r := by simp [exitColumns, hb]
    exact False.elim ((not_le_of_gt hc) (Finset.le_max' _ _ hm))

private theorem inputs_false_of_outputs_false {o : Occupation} (h : o.Ice)
    (he : o.east = false) (hn : o.north = false) : o.west = false ∧ o.south = false := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> simp_all [Occupation.Ice, Bool.toNat]

private theorem west_true_of_south_false {o : Occupation} (h : o.Ice)
    (hs : o.south = false) (ho : o.east = true ∨ o.north = true) : o.west = true := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases e <;> cases n <;> simp_all [Occupation.Ice, Bool.toNat]

/-- Horizontal edges beyond the last exiting vertical edge are empty. -/
theorem horizontal_false_right_of_outerColumn {N : ℕ} (σ : Configuration N) (r : Fin N)
    (k : Fin (N + 1)) (hk : (outerColumn σ r).val < k.val) :
    σ.val.horizontal r k = false := by
  induction k using Fin.reverseInduction with
  | last => exact σ.prop.east r
  | cast c ih =>
    have hNorth := north_false_of_outerColumn_lt σ r c hk
    have hEast := ih (by simpa [Fin.val_succ] using hk.trans (Nat.lt_succ_self c.val))
    exact (inputs_false_of_outputs_false (σ.prop.ice r c) hEast hNorth).1

theorem occupation_empty_right_of_outerColumn {N : ℕ} (σ : Configuration N) (r c : Fin N)
    (hc : outerColumn σ r < c) : σ.val.occupation r c = Vertex.empty.occupation := by
  have hn := north_false_of_outerColumn_lt σ r c hc
  have he : σ.val.horizontal r c.succ = false :=
    horizontal_false_right_of_outerColumn σ r c.succ
      (Nat.lt_trans hc (Nat.lt_succ_self c.val))
  obtain ⟨hw, hs⟩ := inputs_false_of_outputs_false (σ.prop.ice r c) he hn
  change σ.val.horizontal r c.castSucc = false at hw
  change σ.val.vertical r.castSucc c = false at hs
  simp [Edges.occupation, Vertex.occupation, hw, hs, he, hn]

/-- A column between all the south edges and the rightmost north edge
is reached by a horizontal segment entering from its west. -/
theorem west_true_before_outerColumn {N : ℕ} (σ : Configuration N) (r : Fin N)
    (lo : ℕ) (hSouth : ∀ c : Fin N, lo ≤ c.val → σ.val.vertical r.castSucc c = false)
    (c : Fin N) (hl : lo ≤ c.val) (hr : c ≤ outerColumn σ r) :
    σ.val.horizontal r c.castSucc = true := by
  have hCut (k : Fin (N + 1)) (hlo : lo ≤ k.val)
      (hhi : k.val ≤ (outerColumn σ r).val) : σ.val.horizontal r k = true := by
    induction k using Fin.reverseInduction with
    | last => have hn := (outerColumn σ r).isLt; simp at hhi; omega
    | cast j ih =>
      apply west_true_of_south_false (σ.prop.ice r j) (hSouth j hlo)
      by_cases hj : j = outerColumn σ r
      · exact Or.inr (hj ▸ north_outerColumn σ r)
      · have hlt : j < outerColumn σ r := lt_of_le_of_ne hhi hj
        exact Or.inl (ih (by simpa [Fin.val_succ] using hlo.trans (Nat.le_succ j.val))
          (by simpa [Fin.val_succ] using hlt))
  exact hCut c.castSucc hl hr

/-- The path column (R_N(r+1)), as an integer in the paper's coordinates. -/
def exitPosition {N : ℕ} (σ : Configuration N) (r : Fin N) : ℤ :=
  ((outerColumn σ r).val : ℤ) + 1

theorem exitPosition_bounds {N : ℕ} (σ : Configuration N) (r : Fin N) :
    1 ≤ exitPosition σ r ∧ exitPosition σ r ≤ (N : ℤ) := by
  unfold exitPosition
  have h := (outerColumn σ r).isLt
  omega

@[simp] theorem exitPosition_last {n : ℕ} (σ : Configuration (n + 1)) :
    exitPosition σ (Fin.last n) = (n + 1 : ℕ) := by
  have hs : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  have hm : Fin.last n ∈ exitColumns σ (Fin.last n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs, σ.prop.north]⟩
  have hm' : Fin.last n ≤ outerColumn σ (Fin.last n) := Finset.le_max' _ _ hm
  have h : outerColumn σ (Fin.last n) = Fin.last n :=
    le_antisymm (Fin.le_last _) hm'
  simp [exitPosition, h]

/-- Walk displacements at the successive cuts, before the shift (N-ell). -/
structure Walk (N : ℕ) where
  displacement : Fin (N + 1) → ℤ
  start : displacement 0 = 0
  monotone : Monotone displacement

namespace Walk

def column {N : ℕ} (walk : Walk N) (l : ℕ) (k : Fin (N + 1)) : ℤ :=
  entryColumn N l (walk.displacement k)

theorem column_monotone {N : ℕ} (walk : Walk N) (l : ℕ) :
    Monotone (walk.column l) := fun _ _ h => add_le_add_right (walk.monotone h) _

/-- Probe bits are clipped at the east boundary by the domain of the
column index. The visit after that clipping carries an east exit edge. -/
def occupation {N : ℕ} (walk : Walk N) (l : ℕ) (r c : Fin N) : Occupation :=
  let x : ℤ := (c.val : ℤ) + 1
  let a := walk.column l r.castSucc
  let b := walk.column l r.succ
  ⟨decide (a < x ∧ x ≤ b), decide (a = x),
    decide (a ≤ x ∧ x < b), decide (b = x)⟩

theorem occupation_empty_of_col_lt {N : ℕ} (walk : Walk N) (l : ℕ) (r c : Fin N)
    (h : (c.val : ℤ) + 1 < walk.column l r.castSucc) :
    walk.occupation l r c = Vertex.empty.occupation := by
  have hab := walk.column_monotone l
    (show r.castSucc ≤ r.succ by change r.val ≤ r.val + 1; omega)
  have hb : (c.val : ℤ) + 1 < walk.column l r.succ := h.trans_le hab
  simp [occupation, Vertex.occupation, not_lt_of_ge h.le, ne_of_gt h, not_le_of_gt h, ne_of_gt hb]

end Walk

/-- The only permitted shared vertex: a west-to-north outermost turn
and the south-to-east probe turn. The two turns have disjoint edges. -/
def Contact {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ) (r c : Fin N) : Prop :=
  c = outerColumn σ r ∧
  σ.val.occupation r c = Vertex.westToNorth.occupation ∧
  walk.occupation l r c = Vertex.southToEast.occupation

instance {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ) (r c : Fin N) :
    Decidable (Contact σ walk l r c) := by unfold Contact; infer_instance

def Compatible {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ) (r c : Fin N) : Prop :=
  σ.val.occupation r c = Vertex.empty.occupation ∨
  walk.occupation l r c = Vertex.empty.occupation ∨ Contact σ walk l r c

/-- Admissibility from Definition 2.4, expressed through the edge bits. -/
structure Admissible {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ) : Prop where
  entrance : 1 ≤ walk.column l 0
  exit : ∃ r : Fin N, (N : ℤ) < walk.column l r.succ
  compatible : ∀ r c, Compatible σ walk l r c

/-- Acceptance for a fixed realization of the open contact marks. -/
def Accepted {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ)
    (openVertex : Fin N → Fin N → Bool) : Prop :=
  Admissible σ walk l ∧ ∀ r c, Contact σ walk l r c → openVertex r c = true

/-- `D₀` of (2.9), evaluated from the rightmost occupied north edges. -/
def firstContact {n : ℕ} (σ : Configuration (n + 1)) (walk : Walk (n + 1)) : ℤ :=
  firstContactOffset ((n + 1 : ℕ) : ℤ) (exitPosition σ) (fun r => walk.displacement r.castSucc)

theorem firstContact_bounds {n : ℕ} (σ : Configuration (n + 1)) (walk : Walk (n + 1)) :
    0 ≤ firstContact σ walk ∧ firstContact σ walk ≤ (n : ℤ) := by
  have h := firstContactOffset_bounds ((n + 1 : ℕ) : ℤ)
    (exitPosition σ) (fun r => walk.displacement r.castSucc)
    (fun r => (exitPosition_bounds σ r).2) (fun r => by
      have hr := walk.monotone (Fin.zero_le r.castSucc)
      rw [walk.start] at hr
      exact hr) (exitPosition_bounds σ 0).1 walk.start
  simpa [firstContact] using h

theorem admissible_of_lt_firstContact {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (l : ℕ) (hl : (l : ℤ) < firstContact σ walk) :
    Admissible σ walk l ∧ ∀ r c, ¬ Contact σ walk l r c := by
  have hRight : ∀ r : Fin (n + 1), exitPosition σ r < walk.column l r.castSucc :=
    (lt_firstContactOffset_iff _ _ _ _).1 hl
  have hEmpty (r c : Fin (n + 1)) (hc : c ≤ outerColumn σ r) :
      walk.occupation l r c = Vertex.empty.occupation := by
    apply walk.occupation_empty_of_col_lt
    exact (add_le_add_left (Int.ofNat_le.mpr hc) 1).trans_lt (hRight r)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (exitPosition_bounds σ 0).1.trans (hRight 0).le
  · refine ⟨Fin.last n, ?_⟩
    have hEnd := hRight (Fin.last n)
    rw [exitPosition_last] at hEnd
    exact hEnd.trans_le (walk.column_monotone l (by
      change n ≤ n + 1
      omega))
  · intro r c
    by_cases h : c ≤ outerColumn σ r
    · exact Or.inr (Or.inl (hEmpty r c h))
    · exact Or.inl (occupation_empty_right_of_outerColumn σ r c (lt_of_not_ge h))
  · intro r c h
    have hh := (hEmpty r c h.1.le).symm.trans h.2.2
    exact (by decide : Vertex.empty ≠ Vertex.southToEast) (Vertex.occupation_injective hh)

/-- At the first row where the probe enters to the left of the
outermost exit, its entry vertex is occupied in the original grid. -/
theorem base_nonempty_at_first_left_hit {n : ℕ} (σ : Configuration (n + 1))
    (r c : Fin (n + 1)) (hc : c < outerColumn σ r)
    (hPrev : ∀ j : Fin (n + 1), j < r → outerColumn σ j ≤ c) :
    σ.val.occupation r c ≠ Vertex.empty.occupation := by
  have hWest (h : σ.val.horizontal r c.castSucc = true) :
      σ.val.occupation r c ≠ Vertex.empty.occupation := by
    intro he
    have hh := congrArg Occupation.west he
    change σ.val.horizontal r c.castSucc = false at hh
    simp [h] at hh
  cases r using Fin.cases with
  | zero =>
    apply hWest
    exact west_true_before_outerColumn σ 0 0
      (fun col _ => σ.prop.south col) c (Nat.zero_le _) hc.le
  | succ j =>
    have hle : outerColumn σ j.castSucc ≤ c :=
      hPrev j.castSucc (show j.castSucc < j.succ by
        change j.val < j.val + 1
        omega)
    have hCut : (j.succ).castSucc = (j.castSucc).succ := Fin.ext rfl
    by_cases hEq : outerColumn σ j.castSucc = c
    · intro he
      have hh := congrArg Occupation.south he
      change σ.val.vertical (j.succ).castSucc c = false at hh
      rw [hCut, ← hEq, north_outerColumn] at hh
      contradiction
    · apply hWest
      have hLt := lt_of_le_of_ne hle hEq
      apply west_true_before_outerColumn σ j.succ ((outerColumn σ j.castSucc).val + 1)
        _ c (Nat.succ_le_of_lt hLt) hc.le
      intro col hcol
      rw [hCut]
      exact north_false_of_outerColumn_lt σ j.castSucc col (Nat.lt_of_succ_le hcol)

theorem not_admissible_above_firstContact {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (l : ℕ) (hl : firstContact σ walk < (l : ℤ)) :
    ¬ Admissible σ walk l := by
  intro hAd
  obtain ⟨r, hr, _, hPrev⟩ := first_violation ((n + 1 : ℕ) : ℤ) (l : ℤ)
    (exitPosition σ) (fun i => walk.displacement i.castSucc)
    (fun i j h => walk.monotone (show i.castSucc ≤ j.castSucc from h)) hl
  change walk.column l r.castSucc < exitPosition σ r at hr
  have hlo : 1 ≤ walk.column l r.castSucc :=
    hAd.entrance.trans (walk.column_monotone l (Fin.zero_le _))
  have hhi := (exitPosition_bounds σ r).2
  have hcast : (((walk.column l r.castSucc - 1).toNat : ℕ) : ℤ) =
      walk.column l r.castSucc - 1 := Int.toNat_of_nonneg (by omega)
  let c : Fin (n + 1) := ⟨(walk.column l r.castSucc - 1).toNat, by omega⟩
  have hx : (c.val : ℤ) + 1 = walk.column l r.castSucc := by
    dsimp [c]
    omega
  have hc : c < outerColumn σ r := by
    change c.val < (outerColumn σ r).val
    unfold exitPosition at hr
    omega
  have hPrevious : ∀ j : Fin (n + 1), j < r → outerColumn σ j ≤ c := by
    intro j hj
    have hh := hPrev j hj
    change (outerColumn σ j).val ≤ c.val
    change (outerColumn σ j).val + (1 : ℤ) ≤ walk.column l r.castSucc at hh
    omega
  have hNonempty := base_nonempty_at_first_left_hit σ r c hc hPrevious
  have hProbe : walk.occupation l r c ≠ Vertex.empty.occupation := by
    intro he
    have hh := congrArg Occupation.south he
    simp [Walk.occupation, Vertex.occupation, hx] at hh
  rcases hAd.compatible r c with h | h | h
  · exact hNonempty h
  · exact hProbe h
  · exact (ne_of_lt hc) h.1

/-- The first rejected offset of Definition 2.4. -/
noncomputable def firstRejection {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (openVertex : Fin (n + 1) → Fin (n + 1) → Bool) : ℕ :=
  rejectionOffset (firstContact σ walk).toNat (fun l => Accepted σ walk l openVertex)

theorem firstRejection_bounds {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (openVertex : Fin (n + 1) → Fin (n + 1) → Bool) :
    (firstContact σ walk).toNat ≤ firstRejection σ walk openVertex ∧
    firstRejection σ walk openVertex ≤ (firstContact σ walk).toNat + 1 :=
  rejectionOffset_bounds _ _

/-- The cutoff assertion of Proposition 2.5 for the concrete probe. -/
theorem accepted_iff_lt_firstRejection {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (openVertex : Fin (n + 1) → Fin (n + 1) → Bool) (l : ℕ) :
    Accepted σ walk l openVertex ↔ l < firstRejection σ walk openVertex := by
  have hcast := Int.toNat_of_nonneg (firstContact_bounds σ walk).1
  refine accepted_iff_lt_rejectionOffset _ (fun j => Accepted σ walk j openVertex) ?_ ?_ l
  · intro j hj
    have hlt : (j : ℤ) < firstContact σ walk := by omega
    obtain ⟨hAd, hNoContact⟩ := admissible_of_lt_firstContact σ walk j hlt
    exact ⟨hAd, fun r c h => (hNoContact r c h).elim⟩
  · intro j hj hAccepted
    have hlt : firstContact σ walk < (j : ℤ) := by omega
    exact not_admissible_above_firstContact σ walk j hlt hAccepted.1

theorem isLeast_rejected {n : ℕ} (σ : Configuration (n + 1)) (walk : Walk (n + 1))
    (openVertex : Fin (n + 1) → Fin (n + 1) → Bool) :
    IsLeast {l | ¬ Accepted σ walk l openVertex} (firstRejection σ walk openVertex) := by
  constructor
  · exact fun h => (lt_irrefl _) ((accepted_iff_lt_firstRejection σ walk openVertex _).1 h)
  · intro l hl
    exact le_of_not_gt (fun h => hl ((accepted_iff_lt_firstRejection σ walk openVertex l).2 h))

/-- The probe can share a vertex with the outermost path only at a tie
between the entry column of the probe and the exit column of that path. -/
theorem Contact.column_eq {N : ℕ} {σ : Configuration N} {walk : Walk N}
    {l : ℕ} {r c : Fin N} (h : Contact σ walk l r c) :
    walk.column l r.castSucc = exitPosition σ r := by
  have hs := congrArg Occupation.south h.2.2
  have ht : walk.column l r.castSucc = (c.val : ℤ) + 1 := by
    simpa [Walk.occupation, Vertex.occupation] using hs
  rw [h.1] at ht
  exact ht

theorem compatible_at_tie_iff {N : ℕ} (σ : Configuration N) (walk : Walk N)
    (l : ℕ) (r : Fin N) (ht : walk.column l r.castSucc = exitPosition σ r) :
    Compatible σ walk l r (outerColumn σ r) ↔
      σ.val.occupation r (outerColumn σ r) = Vertex.westToNorth.occupation ∧
        walk.column l r.castSucc < walk.column l r.succ := by
  have hN := north_outerColumn σ r
  have hBase : σ.val.occupation r (outerColumn σ r) ≠ Vertex.empty.occupation := by
    intro h
    have hn := congrArg Occupation.north h
    change σ.val.vertical r.succ (outerColumn σ r) = false at hn
    rw [hN] at hn
    contradiction
  have hWalk : walk.occupation l r (outerColumn σ r) ≠ Vertex.empty.occupation := by
    intro h
    have hs := congrArg Occupation.south h
    simp [Walk.occupation, Vertex.occupation, ht, exitPosition] at hs
  constructor
  · intro h
    obtain h | h | h := h
    · exact (hBase h).elim
    · exact (hWalk h).elim
    · refine ⟨h.2.1, ?_⟩
      have he := congrArg Occupation.east h.2.2
      simpa [Walk.occupation, Vertex.occupation, ht, exitPosition] using he
  · rintro ⟨hBaseTurn, hStep⟩
    have hStep' : ((outerColumn σ r).val : ℤ) + 1 < walk.column l r.succ := by
      rw [ht, exitPosition] at hStep
      exact hStep
    refine Or.inr (Or.inr ⟨rfl, hBaseTurn, ?_⟩)
    simp [Walk.occupation, Vertex.occupation, ht, exitPosition, hStep', ne_of_gt hStep']

/-- The row test for admissibility, including the exact condition at
critical contact. Every shared vertex is represented by one tied row. -/
theorem admissible_iff_row_test {n : ℕ} (σ : Configuration (n + 1)) (walk : Walk (n + 1))
    (l : ℕ) :
    Admissible σ walk l ↔
      (∀ r : Fin (n + 1), exitPosition σ r ≤ walk.column l r.castSucc) ∧
      (∃ r : Fin (n + 1), ((n + 1 : ℕ) : ℤ) < walk.column l r.succ) ∧
      ∀ r : Fin (n + 1), walk.column l r.castSucc = exitPosition σ r →
        σ.val.occupation r (outerColumn σ r) = Vertex.westToNorth.occupation ∧
          walk.column l r.castSucc < walk.column l r.succ := by
  constructor
  · intro ha
    refine ⟨?_, ha.exit, fun r ht => (compatible_at_tie_iff σ walk l r ht).1
      (ha.compatible r (outerColumn σ r))⟩
    intro r
    by_contra! hr
    have hh := (firstContactOffset_lt_iff ((n + 1 : ℕ) : ℤ) (l : ℤ)
      (exitPosition σ) (fun i => walk.displacement i.castSucc)).2 ⟨r, hr⟩
    exact not_admissible_above_firstContact σ walk l hh ha
  · rintro ⟨hRows, hExit, hTie⟩
    refine ⟨(exitPosition_bounds σ 0).1.trans (hRows 0), hExit, ?_⟩
    intro r c
    rcases lt_trichotomy c (outerColumn σ r) with hc | rfl | hc
    · have hc' : (c.val : ℤ) < (outerColumn σ r).val := Int.ofNat_lt.mpr hc
      have hLess : (c.val : ℤ) + 1 < exitPosition σ r := add_lt_add_left hc' 1
      exact Or.inr (Or.inl (walk.occupation_empty_of_col_lt l r c (hLess.trans_le (hRows r))))
    · rcases (hRows r).lt_or_eq with hr | hr
      · exact Or.inr (Or.inl (walk.occupation_empty_of_col_lt l r _ hr))
      · exact (compatible_at_tie_iff σ walk l r hr.symm).2 (hTie r hr.symm)
    · exact Or.inl (occupation_empty_right_of_outerColumn σ r c hc)

/-- Bitwise union when inserting the probe. Compatibility guarantees
the two occupations use disjoint edges. -/
def merge (a b : Occupation) : Occupation :=
  ⟨a.west || b.west, a.south || b.south, a.east || b.east, a.north || b.north⟩

private theorem merge_empty_left (o : Occupation) :
    merge Vertex.empty.occupation o = o := by cases o; rfl

private theorem merge_empty_right (o : Occupation) :
    merge o Vertex.empty.occupation = o := by cases o; simp [merge, Vertex.occupation]

private theorem merge_turns :
    merge Vertex.westToNorth.occupation Vertex.southToEast.occupation =
      Vertex.full.occupation := rfl

/-- One-vertex factor in the insertion calculation for Proposition 2.7,
after dividing each vertex weight by (a). -/
theorem merged_weight {N : ℕ} (W : Weights) (σ : Configuration N) (walk : Walk N)
    (l : ℕ) (r c : Fin N) (h : Compatible σ walk l r c) :
    (merge (σ.val.occupation r c) (walk.occupation l r c)).weight W / W.a =
      ((σ.val.occupation r c).weight W / W.a) *
      ((walk.occupation l r c).weight W / W.a) *
      (if Contact σ walk l r c then W.contactFactor else 1) := by
  classical
  obtain h | h | h := h
  · have hc : ¬ Contact σ walk l r c := by
      intro hc
      exact (by decide : Vertex.empty ≠ Vertex.westToNorth)
        (Vertex.occupation_injective (h.symm.trans hc.2.1))
    rw [h, merge_empty_left, if_neg hc]
    simp [ne_of_gt W.a_pos, Vertex.occupation, Occupation.weight]
  · have hc : ¬ Contact σ walk l r c := by
      intro hc
      exact (by decide : Vertex.empty ≠ Vertex.southToEast)
        (Vertex.occupation_injective (h.symm.trans hc.2.2))
    rw [h, merge_empty_right, if_neg hc]
    simp [ne_of_gt W.a_pos, Vertex.occupation, Occupation.weight]
  · rw [if_pos h, h.2.1, h.2.2, merge_turns]
    simpa [Weights.turnRatio, pow_two, ne_of_gt W.a_pos, Vertex.occupation,
      Occupation.weight] using W.normalized_contact.symm

end SixVertexJams.Probe
