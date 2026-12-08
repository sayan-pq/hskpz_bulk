import SixVertexJams.Paths
import SixVertexJams.Gibbs

namespace SixVertexJams.Resampling

/-- A rectangular block of `m+1` ranks and `n+1` rows, with all selected
paths already present in the first row. Rank and row positions are zero-
and one-based respectively, as in `PathCoordinates`. -/
structure Block (N m n : ℕ) where
  firstRank : ℕ
  firstRow : ℕ
  allPresent : firstRank + m + 1 ≤ firstRow
  lastRow_le : firstRow + n ≤ N

/-- A valid coordinate of a triangular array. -/
abbrev Point (N : ℕ) := Σ s : Fin (N + 1), Fin s.val

private def point {N : ℕ} (s j : ℕ) (hs : s ≤ N) (hj : j < s) : Point N :=
  ⟨⟨s, Nat.lt_succ_of_le hs⟩, ⟨j, hj⟩⟩

theorem point_eq {N : ℕ} {p q : Point N}
    (hs : p.1.val = q.1.val) (hj : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨s, j⟩
  rcases q with ⟨s', j'⟩
  obtain rfl := Fin.ext hs
  obtain rfl := Fin.ext hj
  rfl

/-- A coordinate, indexed by its global row and rank. -/
def coordinate {N : ℕ} (P : PathCoordinates N) {s j : ℕ} (hs : s ≤ N) (hj : j < s) : Fin N :=
  P.column (point s j hs hj).1 (point s j hs hj).2

theorem coordinate_order {N : ℕ} (P : PathCoordinates N) {s j : ℕ}
    (hs : s ≤ N) (hj : j + 1 < s) :
    coordinate P hs hj < coordinate P hs (by omega : j < s) :=
  P.strictAnti_column _ (show (⟨j, by omega⟩ : Fin s) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)

theorem coordinate_step {N : ℕ} (P : PathCoordinates N) {s j : ℕ}
    (hs : s + 1 ≤ N) (hj : j < s) :
    coordinate P (by omega : s ≤ N) hj ≤ coordinate P hs (by omega : j < s + 1) :=
  (P.stagger ⟨s, hs⟩ ⟨j, hj⟩).2

theorem coordinate_stagger {N : ℕ} (P : PathCoordinates N) {s j : ℕ}
    (hs : s + 1 ≤ N) (hj : j < s) :
    coordinate P hs (by omega : j + 1 < s + 1) ≤ coordinate P (by omega : s ≤ N) hj :=
  (P.stagger ⟨s, hs⟩ ⟨j, hj⟩).1

namespace Block

/-- A block with the one-based rank and row ranges in Proposition 2.1.
The type records the number of additional ranks and the number of row
transitions. -/
def ofManuscript (N r last s₁ s₂ : ℕ) (hr : 1 ≤ r) (hrLast : r ≤ last)
    (hs₁ : min (last + 1) N ≤ s₁) (hs : s₁ < s₂) (hs₂ : s₂ ≤ N) :
    Block N (last - r) (s₂ - s₁) where
  firstRank := r - 1
  firstRow := s₁
  allPresent := by omega
  lastRow_le := by omega

def absRow {N m n : ℕ} (B : Block N m n) (t : Fin (n + 1)) : ℕ := B.firstRow + t.val

def absRank {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) : ℕ := B.firstRank + j.val

def lastRank {N m n : ℕ} (B : Block N m n) : ℕ := B.firstRank + m

def endRow {N m n : ℕ} (B : Block N m n) : ℕ := B.firstRow + n

theorem absRow_le {N m n : ℕ} (B : Block N m n) (t : Fin (n + 1)) : B.absRow t ≤ N := by
  unfold absRow
  have := t.isLt
  have := B.lastRow_le
  omega

theorem absRank_lt_absRow {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1))
    (t : Fin (n + 1)) : B.absRank j < B.absRow t := by
  unfold absRank absRow
  have := j.isLt
  have := B.allPresent
  omega

/-- Coordinates on the closed block. Its endpoints are part of the exterior. -/
def OnBlock {N m n : ℕ} (B : Block N m n) (p : Point N) : Prop :=
  B.firstRank ≤ p.2.val ∧ p.2.val ≤ B.lastRank ∧ B.firstRow ≤ p.1.val ∧ p.1.val ≤ B.endRow

def Inside {N m n : ℕ} (B : Block N m n) (p : Point N) : Prop :=
  B.firstRank ≤ p.2.val ∧ p.2.val ≤ B.lastRank ∧ B.firstRow < p.1.val ∧ p.1.val < B.endRow

/-- Construct an actual coordinate from a rectangular array address. -/
def address {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) (t : Fin (n + 1)) : Point N :=
  point (B.absRow t) (B.absRank j) (B.absRow_le t) (B.absRank_lt_absRow j t)

theorem address_onBlock {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) (t : Fin (n + 1)) :
    B.OnBlock (B.address j t) := by
  have hj := j.isLt
  have ht := t.isLt
  simp only [OnBlock, address, point, absRank, absRow, lastRank, endRow]
  omega

/-- The observations kept fixed by resampling. -/
abbrev ExteriorPoint {N m n : ℕ} (B : Block N m n) := {p : Point N // ¬ B.Inside p}

def exterior {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N) : B.ExteriorPoint → Fin N :=
  fun p => P.column p.val.1 p.val.2

def extract {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N) : RowBridge.Array m n N :=
  fun (j, t) => coordinate P (B.absRow_le t) (B.absRank_lt_absRow j t)

def lowerRank {N m n : ℕ} (B : Block N m n) : ℕ := B.lastRank + 1

/-- The next rank below the block, at times when that rank has entered. -/
def lowerColumn {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (t : Fin (n + 1)) (h : B.lowerRank < B.absRow t) : Fin N :=
  coordinate P (B.absRow_le t) h

/-- The preceding rank, if the block is below the outermost path. -/
def upperColumn {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (t : Fin (n + 1)) (_h : 0 < B.firstRank) : Fin N :=
  coordinate P (B.absRow_le t) (by
    have := B.allPresent
    unfold absRow
    show B.firstRank - 1 < B.firstRow + t.val
    omega)

/-- Endpoints and adjacent exterior walls, read from a fixed configuration.
A lower contact becomes active in the row where the next path enters. -/
def data {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N) : RowBridge.Data m n N where
  start := fun j => B.extract P (j, 0)
  finish := fun j => B.extract P (j, Fin.last n)
  lower :=
    { height := fun t =>
        if h : B.lowerRank < B.absRow t then (B.lowerColumn P t h).val else 0
      orderActive := fun t => decide (B.lowerRank < B.absRow t)
      contactActive := fun t => decide (B.lowerRank < B.absRow t.succ) }
  upper :=
    { height := fun t =>
        if h : 0 < B.firstRank then (B.upperColumn P t h).val else 0
      orderActive := fun _ => decide (0 < B.firstRank)
      contactActive := fun _ => decide (0 < B.firstRank) }

/-- Its endpoint and wall restrictions after interpreting the finite bridge
addresses as the corresponding global indices. -/
structure Compatible {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) : Prop where
  start : ∀ j, x (j, 0) = B.extract P (j, 0)
  finish : ∀ j, x (j, Fin.last n) = B.extract P (j, Fin.last n)
  step : ∀ j (t : Fin n), x (j, t.castSucc) ≤ x (j, t.succ)
  order : ∀ (j : Fin m) t, x (j.succ, t) < x (j.castSucc, t)
  contact : ∀ (j : Fin m) (t : Fin n), x (j.succ, t.succ) ≤ x (j.castSucc, t.castSucc)
  lowerOrder : ∀ t (h : B.lowerRank < B.absRow t), B.lowerColumn P t h < x (Fin.last m, t)
  upperOrder : ∀ t (h : 0 < B.firstRank), x (0, t) < B.upperColumn P t h
  lowerContact : ∀ (t : Fin n) (h : B.lowerRank < B.absRow t.succ),
    B.lowerColumn P t.succ h ≤ x (Fin.last m, t.castSucc)
  upperContact : ∀ (t : Fin n) (h : 0 < B.firstRank),
    x (0, t.succ) ≤ B.upperColumn P t.castSucc h

private theorem absRow_castSucc {N m n : ℕ} (B : Block N m n) (t : Fin n) :
    B.absRow t.castSucc = B.firstRow + t.val := rfl
private theorem absRow_succ {N m n : ℕ} (B : Block N m n) (t : Fin n) :
    B.absRow t.succ = (B.firstRow + t.val) + 1 := by
  change B.firstRow + (t.val + 1) = (B.firstRow + t.val) + 1
  omega
private theorem absRank_castSucc {N m n : ℕ} (B : Block N m n) (j : Fin m) :
    B.absRank j.castSucc = B.firstRank + j.val := rfl
private theorem absRank_succ {N m n : ℕ} (B : Block N m n) (j : Fin m) :
    B.absRank j.succ = (B.firstRank + j.val) + 1 := by
  change B.firstRank + (j.val + 1) = (B.firstRank + j.val) + 1
  omega

private theorem lowerOrder_iff {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (t : Fin (n + 1)) :
    RowBridge.factorAllows 0 (B.data P) (.lowerOrder t) x ↔
    ∀ h : B.lowerRank < B.absRow t, B.lowerColumn P t h < x (Fin.last m, t) := by
  change (∀ z, (B.data P).lower.orderAt t = some z →
    z < RowBridge.column 0 (x (Fin.last m, t))) ↔ _
  by_cases h : B.lowerRank < B.absRow t <;>
    simp [data, RowBridge.Wall.orderAt, h, RowBridge.column]

private theorem upperOrder_iff {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (t : Fin (n + 1)) :
    RowBridge.factorAllows 0 (B.data P) (.upperOrder t) x ↔
    ∀ h : 0 < B.firstRank, x (0, t) < B.upperColumn P t h := by
  change (∀ z, (B.data P).upper.orderAt t = some z →
    RowBridge.column 0 (x (0, t)) < z) ↔ _
  by_cases h : 0 < B.firstRank <;>
    simp [data, RowBridge.Wall.orderAt, h, RowBridge.column]

private theorem lowerContact_iff {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (t : Fin n) :
    RowBridge.factorAllows 0 (B.data P) (.lowerContact t) x ↔
    ∀ h : B.lowerRank < B.absRow t.succ, B.lowerColumn P t.succ h ≤ x (Fin.last m, t.castSucc) := by
  change (∀ z, (B.data P).lower.lowerContactAt t = some z →
    z ≤ RowBridge.column 0 (x (Fin.last m, t.castSucc))) ↔ _
  by_cases h : B.lowerRank < B.absRow t.succ <;>
    simp [data, RowBridge.Wall.lowerContactAt, h, RowBridge.column]

private theorem upperContact_iff {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (t : Fin n) :
    RowBridge.factorAllows 0 (B.data P) (.upperContact t) x ↔
    ∀ h : 0 < B.firstRank, x (0, t.succ) ≤ B.upperColumn P t.castSucc h := by
  change (∀ z, (B.data P).upper.upperContactAt t = some z →
    RowBridge.column 0 (x (0, t.succ)) ≤ z) ↔ _
  by_cases h : 0 < B.firstRank <;>
    simp [data, RowBridge.Wall.upperContactAt, h, RowBridge.column]

theorem compatible_iff_allowed {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) :
    B.Compatible P x ↔ RowBridge.Allowed 0 (B.data P) x := by
  constructor
  · intro hx k
    cases k with
    | start j => exact hx.start j
    | finish j => exact hx.finish j
    | step j t => exact hx.step j t
    | order j t => exact hx.order j t
    | contact j t => exact hx.contact j t
    | lowerOrder t => exact (B.lowerOrder_iff P x t).mpr (hx.lowerOrder t)
    | upperOrder t => exact (B.upperOrder_iff P x t).mpr (hx.upperOrder t)
    | lowerContact t => exact (B.lowerContact_iff P x t).mpr (hx.lowerContact t)
    | upperContact t => exact (B.upperContact_iff P x t).mpr (hx.upperContact t)
  · intro hx
    exact ⟨fun j => hx (.start j), fun j => hx (.finish j), fun j t => hx (.step j t),
      fun j t => hx (.order j t), fun j t => hx (.contact j t),
      fun t => (B.lowerOrder_iff P x t).mp (hx (.lowerOrder t)),
      fun t => (B.upperOrder_iff P x t).mp (hx (.upperOrder t)),
      fun t => (B.lowerContact_iff P x t).mp (hx (.lowerContact t)),
      fun t => (B.upperContact_iff P x t).mp (hx (.upperContact t))⟩

theorem coordinate_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) {s j : ℕ} (hs : s ≤ N) (hj : j < s)
    (hout : ¬ B.Inside (point s j hs hj)) : coordinate P hs hj = coordinate Q hs hj :=
  congrFun h ⟨point s j hs hj, hout⟩

theorem lowerColumn_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (t : Fin (n + 1)) (hlo : B.lowerRank < B.absRow t) :
    B.lowerColumn P t hlo = B.lowerColumn Q t hlo := by
  apply B.coordinate_eq_of_exterior h
  simp only [Inside, point, lowerRank]
  omega

theorem upperColumn_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (t : Fin (n + 1)) (hup : 0 < B.firstRank) :
    B.upperColumn P t hup = B.upperColumn Q t hup := by
  apply B.coordinate_eq_of_exterior h
  simp only [Inside, point]
  omega

theorem extract_start_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (j : Fin (m + 1)) :
    B.extract P (j, 0) = B.extract Q (j, 0) := by
  apply B.coordinate_eq_of_exterior h
  simp [Inside, point, absRow]

theorem extract_finish_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (j : Fin (m + 1)) :
    B.extract P (j, Fin.last n) = B.extract Q (j, Fin.last n) := by
  apply B.coordinate_eq_of_exterior h
  simp [Inside, point, absRow, endRow]

theorem extract_compatible {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) : B.Compatible Q (B.extract P) := by
  refine ⟨B.extract_start_eq_of_exterior h, B.extract_finish_eq_of_exterior h,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    have hstep := coordinate_step P (s := B.firstRow + t.val) (j := B.absRank j)
      (by simpa only [← B.absRow_succ] using B.absRow_le t.succ)
      (B.absRank_lt_absRow j t.castSucc)
    simpa [extract, coordinate, point, absRow, Nat.add_assoc] using hstep
  · intro j t
    have hj : (B.firstRank + j.val) + 1 < B.absRow t := by
      simpa only [← B.absRank_succ] using B.absRank_lt_absRow j.succ t
    have horder := coordinate_order P (B.absRow_le t) hj
    simpa [extract, coordinate, point, absRank, Nat.add_assoc] using horder
  · intro j t
    have hcontact := coordinate_stagger P (s := B.firstRow + t.val) (j := B.firstRank + j.val)
      (by simpa only [← B.absRow_succ] using B.absRow_le t.succ)
      (B.absRank_lt_absRow j.castSucc t.castSucc)
    simpa [extract, coordinate, point, absRank, absRow, Nat.add_assoc] using hcontact
  · intro t ht
    rw [← B.lowerColumn_eq_of_exterior h t ht]
    exact coordinate_order P (B.absRow_le t) ht
  · intro t ht
    rw [← B.upperColumn_eq_of_exterior h t ht]
    have hzero : B.absRank (0 : Fin (m + 1)) = (B.firstRank - 1) + 1 := by
      simp [absRank]
      omega
    have horder := coordinate_order P (B.absRow_le t) (j := B.firstRank - 1)
      (by rw [← hzero]; exact B.absRank_lt_absRow 0 t)
    simpa [extract, upperColumn, coordinate, point, hzero] using horder
  · intro t ht
    rw [← B.lowerColumn_eq_of_exterior h t.succ ht]
    have hcontact := coordinate_stagger P (s := B.firstRow + t.val) (j := B.lastRank)
      (by simpa only [← B.absRow_succ] using B.absRow_le t.succ)
      (B.absRank_lt_absRow (Fin.last m) t.castSucc)
    simpa [extract, lowerColumn, coordinate, point, absRow, Nat.add_assoc] using hcontact
  · intro t ht
    rw [← B.upperColumn_eq_of_exterior h t.castSucc ht]
    have hzero : B.absRank (0 : Fin (m + 1)) = (B.firstRank - 1) + 1 := by
      simp [absRank]
      omega
    have hj : B.firstRank - 1 < B.firstRow + t.val := by
      have := B.allPresent
      omega
    have hcontact := coordinate_stagger P (s := B.firstRow + t.val) (j := B.firstRank - 1)
      (by simpa only [← B.absRow_succ] using B.absRow_le t.succ) hj
    simpa [extract, upperColumn, coordinate, point, absRow, hzero, Nat.add_assoc] using hcontact

def localRank {N m n : ℕ} (B : Block N m n) (p : Point N) (hp : B.OnBlock p) :
    Fin (m + 1) := ⟨p.2.val - B.firstRank, by
  simp only [OnBlock, lastRank] at hp
  omega⟩

def localTime {N m n : ℕ} (B : Block N m n) (p : Point N) (hp : B.OnBlock p) :
    Fin (n + 1) := ⟨p.1.val - B.firstRow, by
  simp only [OnBlock, endRow] at hp
  omega⟩

theorem address_local {N m n : ℕ} (B : Block N m n) (p : Point N) (hp : B.OnBlock p) :
    B.address (B.localRank p hp) (B.localTime p hp) = p := by
  apply point_eq
  · exact Nat.add_sub_of_le hp.2.2.1
  · exact Nat.add_sub_of_le hp.1

/-- Replace the entries on the closed block, including its prescribed
endpoints. Compatibility ensures that the endpoints remain unchanged. -/
noncomputable def splice {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (p : Point N) : Fin N := by
  classical
  exact if hp : B.OnBlock p then x (B.localRank p hp, B.localTime p hp) else P.column p.1 p.2

theorem splice_address {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (j : Fin (m + 1)) (t : Fin (n + 1)) :
    B.splice P x (B.address j t) = x (j, t) := by
  classical
  unfold splice
  rw [dif_pos (B.address_onBlock j t)]
  congr 1
  apply Prod.ext
  · apply Fin.ext
    change B.firstRank + j.val - B.firstRank = j.val
    omega
  · apply Fin.ext
    change B.firstRow + t.val - B.firstRow = t.val
    omega

theorem splice_outside {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) (p : Point N) (hout : ¬ B.Inside p) :
    B.splice P x p = P.column p.1 p.2 := by
  classical
  by_cases hon : B.OnBlock p
  · let j := B.localRank p hon
    let t := B.localTime p hon
    have haddress : B.address j t = p := B.address_local p hon
    have hends : p.1.val = B.firstRow ∨ p.1.val = B.endRow := by
      simp only [OnBlock] at hon
      simp only [Inside] at hout
      omega
    have heq : x (j, t) = B.extract P (j, t) := by
      rcases hends with hfirst | hlast
      · have ht : t = 0 := by
          apply Fin.ext
          change p.1.val - B.firstRow = 0
          omega
        rw [ht, hx.start j]
      · have ht : t = Fin.last n := by
          apply Fin.ext
          change p.1.val - B.firstRow = n
          unfold endRow at hlast
          omega
        rw [ht, hx.finish j]
    rw [← haddress, B.splice_address, heq]
    rfl
  · unfold splice
    exact dif_neg hon

private theorem coordinate_congr {N : ℕ} (P : PathCoordinates N)
    {s s' j j' : ℕ} (hs : s ≤ N) (hs' : s' ≤ N) (hj : j < s) (hj' : j' < s')
    (hrow : s = s') (hrank : j = j') :
    coordinate P hs hj = coordinate P hs' hj' := by
  cases hrow
  cases hrank
  rfl

theorem splice_at {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) {s j : ℕ} (hs : s ≤ N) (hj : j < s)
    (a : Fin (m + 1)) (t : Fin (n + 1)) (hrow : B.absRow t = s) (hrank : B.absRank a = j) :
    B.splice P x (point s j hs hj) = x (a, t) := by
  have heq : B.address a t = point s j hs hj := point_eq hrow hrank
  rw [← heq, B.splice_address]

theorem splice_outside_at {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) {s j : ℕ} (hs : s ≤ N) (hj : j < s)
    (hout : ¬ (B.firstRank ≤ j ∧ j ≤ B.lastRank ∧ B.firstRow < s ∧ s < B.endRow)) :
    B.splice P x (point s j hs hj) = coordinate P hs hj :=
  B.splice_outside P x hx _ hout

private def timeAt {N m n : ℕ} (B : Block N m n) (s : ℕ)
    (h₁ : B.firstRow ≤ s) (h₂ : s ≤ B.endRow) : Fin (n + 1) :=
  ⟨s - B.firstRow, by unfold endRow at h₂; omega⟩

private theorem absRow_timeAt {N m n : ℕ} (B : Block N m n) (s : ℕ)
    (h₁ : B.firstRow ≤ s) (h₂ : s ≤ B.endRow) :
    B.absRow (B.timeAt s h₁ h₂) = s :=
  Nat.add_sub_of_le h₁

def transitionAt {N m n : ℕ} (B : Block N m n) (s : ℕ)
    (h₁ : B.firstRow ≤ s) (h₂ : s < B.endRow) : Fin n :=
  ⟨s - B.firstRow, by unfold endRow at h₂; omega⟩

theorem absRow_transition_left {N m n : ℕ} (B : Block N m n) (s : ℕ)
    (h₁ : B.firstRow ≤ s) (h₂ : s < B.endRow) :
    B.absRow (B.transitionAt s h₁ h₂).castSucc = s :=
  Nat.add_sub_of_le h₁

theorem absRow_transition_right {N m n : ℕ} (B : Block N m n) (s : ℕ)
    (h₁ : B.firstRow ≤ s) (h₂ : s < B.endRow) :
    B.absRow (B.transitionAt s h₁ h₂).succ = s + 1 := by
  rw [B.absRow_succ]
  change B.firstRow + (s - B.firstRow) + 1 = s + 1
  rw [Nat.add_sub_of_le h₁]

def rankAt {N m n : ℕ} (B : Block N m n) (j : ℕ)
    (h₁ : B.firstRank ≤ j) (h₂ : j ≤ B.lastRank) : Fin (m + 1) :=
  ⟨j - B.firstRank, by unfold lastRank at h₂; omega⟩

theorem absRank_rankAt {N m n : ℕ} (B : Block N m n) (j : ℕ)
    (h₁ : B.firstRank ≤ j) (h₂ : j ≤ B.lastRank) :
    B.absRank (B.rankAt j h₁ h₂) = j :=
  Nat.add_sub_of_le h₁

private def pairAt {N m n : ℕ} (B : Block N m n) (j : ℕ)
    (h₁ : B.firstRank ≤ j) (h₂ : j < B.lastRank) : Fin m :=
  ⟨j - B.firstRank, by unfold lastRank at h₂; omega⟩

private theorem absRank_pair_left {N m n : ℕ} (B : Block N m n) (j : ℕ)
    (h₁ : B.firstRank ≤ j) (h₂ : j < B.lastRank) :
    B.absRank (B.pairAt j h₁ h₂).castSucc = j :=
  Nat.add_sub_of_le h₁

private theorem absRank_pair_right {N m n : ℕ} (B : Block N m n) (j : ℕ)
    (h₁ : B.firstRank ≤ j) (h₂ : j < B.lastRank) :
    B.absRank (B.pairAt j h₁ h₂).succ = j + 1 := by
  rw [B.absRank_succ]
  change B.firstRank + (j - B.firstRank) + 1 = j + 1
  rw [Nat.add_sub_of_le h₁]

theorem absRank_zero {N m n : ℕ} (B : Block N m n) :
    B.absRank (0 : Fin (m + 1)) = B.firstRank := Nat.add_zero _

theorem absRank_last {N m n : ℕ} (B : Block N m n) :
    B.absRank (Fin.last m) = B.lastRank := rfl

private theorem adjacent_rank_cases {N m n : ℕ} (B : Block N m n) (j : ℕ) :
    (B.firstRank ≤ j ∧ j < B.lastRank) ∨ j + 1 = B.firstRank ∨ j = B.lastRank ∨
      (¬ (B.firstRank ≤ j ∧ j ≤ B.lastRank) ∧ ¬ (B.firstRank ≤ j + 1 ∧ j + 1 ≤ B.lastRank)) := by
  unfold lastRank
  omega

private theorem splice_order {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) {s j : ℕ}
    (hs : s ≤ N) (hj : j + 1 < s) :
    B.splice P x (point s (j + 1) hs hj) < B.splice P x (point s j hs (by omega)) := by
  by_cases hTime : B.firstRow < s ∧ s < B.endRow
  · let t := B.timeAt s hTime.1.le hTime.2.le
    have ht : B.absRow t = s := B.absRow_timeAt s _ _
    rcases B.adjacent_rank_cases j with hPair | hUpper | hLower | hOutside
    · let a := B.pairAt j hPair.1 hPair.2
      rw [B.splice_at P x hs hj a.succ t ht (B.absRank_pair_right j _ _),
        B.splice_at P x hs (by omega : j < s) a.castSucc t ht (B.absRank_pair_left j _ _)]
      exact hx.order a t
    · have hPositive : 0 < B.firstRank := by omega
      have hWall : B.upperColumn P t hPositive = coordinate P hs (by omega : j < s) := by
        apply coordinate_congr
        · exact ht
        · omega
      rw [B.splice_at P x hs hj 0 t ht (B.absRank_zero.trans hUpper.symm),
        B.splice_outside_at P x hx hs (by omega : j < s) (by omega), ← hWall]
      exact hx.upperOrder t hPositive
    · have hPresent : B.lowerRank < B.absRow t := by
        unfold lowerRank
        omega
      have hWall : B.lowerColumn P t hPresent = coordinate P hs hj := by
        apply coordinate_congr
        · exact ht
        · unfold lowerRank
          omega
      rw [B.splice_outside_at P x hx hs hj (by omega),
        B.splice_at P x hs (by omega : j < s) (Fin.last m) t ht (B.absRank_last.trans hLower.symm),
        ← hWall]
      exact hx.lowerOrder t hPresent
    · rw [B.splice_outside_at P x hx hs hj (by omega),
        B.splice_outside_at P x hx hs (by omega : j < s) (by omega)]
      exact coordinate_order P hs hj
  · rw [B.splice_outside_at P x hx hs hj (by omega),
      B.splice_outside_at P x hx hs (by omega : j < s) (by omega)]
    exact coordinate_order P hs hj

private theorem splice_step {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) {s j : ℕ}
    (hs : s + 1 ≤ N) (hj : j < s) :
    B.splice P x (point s j (by omega) hj) ≤ B.splice P x (point (s + 1) j hs (by omega)) := by
  have hs₀ : s ≤ N := by omega
  have hj₁ : j < s + 1 := by omega
  by_cases hTime : B.firstRow ≤ s ∧ s < B.endRow
  · by_cases hRank : B.firstRank ≤ j ∧ j ≤ B.lastRank
    · let t := B.transitionAt s hTime.1 hTime.2
      let a := B.rankAt j hRank.1 hRank.2
      have ht₀ : B.absRow t.castSucc = s := B.absRow_transition_left s _ _
      have ht₁ : B.absRow t.succ = s + 1 := B.absRow_transition_right s _ _
      have ha : B.absRank a = j := B.absRank_rankAt j _ _
      rw [B.splice_at P x hs₀ hj a t.castSucc ht₀ ha,
        B.splice_at P x hs hj₁ a t.succ ht₁ ha]
      exact hx.step a t
    · rw [B.splice_outside_at P x hx hs₀ hj (by omega),
        B.splice_outside_at P x hx hs hj₁ (by omega)]
      exact coordinate_step P hs hj
  · rw [B.splice_outside_at P x hx hs₀ hj (by omega),
      B.splice_outside_at P x hx hs hj₁ (by omega)]
    exact coordinate_step P hs hj

private theorem splice_stagger {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) {s j : ℕ}
    (hs : s + 1 ≤ N) (hj : j < s) :
    B.splice P x (point (s + 1) (j + 1) hs (by omega)) ≤
      B.splice P x (point s j (by omega) hj) := by
  have hs₀ : s ≤ N := by omega
  have hj₁ : j + 1 < s + 1 := by omega
  by_cases hTime : B.firstRow ≤ s ∧ s < B.endRow
  · let t := B.transitionAt s hTime.1 hTime.2
    have ht₀ : B.absRow t.castSucc = s := B.absRow_transition_left s _ _
    have ht₁ : B.absRow t.succ = s + 1 := B.absRow_transition_right s _ _
    rcases B.adjacent_rank_cases j with hPair | hUpper | hLower | hOutside
    · let a := B.pairAt j hPair.1 hPair.2
      rw [B.splice_at P x hs hj₁ a.succ t.succ ht₁ (B.absRank_pair_right j _ _),
        B.splice_at P x hs₀ hj a.castSucc t.castSucc ht₀ (B.absRank_pair_left j _ _)]
      exact hx.contact a t
    · have hPositive : 0 < B.firstRank := by omega
      have hWall : B.upperColumn P t.castSucc hPositive = coordinate P hs₀ hj := by
        apply coordinate_congr
        · exact ht₀
        · omega
      rw [B.splice_at P x hs hj₁ 0 t.succ ht₁ (B.absRank_zero.trans hUpper.symm),
        B.splice_outside_at P x hx hs₀ hj (by omega), ← hWall]
      exact hx.upperContact t hPositive
    · have hPresent : B.lowerRank < B.absRow t.succ := by
        unfold lowerRank
        omega
      have hWall : B.lowerColumn P t.succ hPresent = coordinate P hs hj₁ := by
        apply coordinate_congr
        · exact ht₁
        · unfold lowerRank
          omega
      rw [B.splice_outside_at P x hx hs hj₁ (by omega),
        B.splice_at P x hs₀ hj (Fin.last m) t.castSucc ht₀ (B.absRank_last.trans hLower.symm),
        ← hWall]
      exact hx.lowerContact t hPresent
    · rw [B.splice_outside_at P x hx hs hj₁ (by omega),
        B.splice_outside_at P x hx hs₀ hj (by omega)]
      exact coordinate_stagger P hs hj
  · rw [B.splice_outside_at P x hx hs hj₁ (by omega),
      B.splice_outside_at P x hx hs₀ hj (by omega)]
    exact coordinate_stagger P hs hj

/-- Glue a compatible rectangle to the fixed exterior to obtain legal
triangular path coordinates. -/
noncomputable def patch {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) : PathCoordinates N where
  column := fun s j => B.splice P x ⟨s, j⟩
  strictAnti_column := by
    intro cut
    refine Fin.cases ?_ (fun s => ?_) cut
    · intro j
      exact Fin.elim0 j
    · apply Fin.strictAnti_iff_succ_lt.mpr
      intro j
      exact B.splice_order P x hx (Nat.succ_le_of_lt s.isLt) (Nat.succ_lt_succ j.isLt)
  stagger := by
    intro row j
    exact ⟨B.splice_stagger P x hx row.isLt j.isLt, B.splice_step P x hx row.isLt j.isLt⟩

@[simp] theorem exterior_patch {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) :
    B.exterior (B.patch P x hx) = B.exterior P := by
  funext p
  exact B.splice_outside P x hx p.val p.property

@[simp] theorem extract_patch {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (x : RowBridge.Array m n N) (hx : B.Compatible P x) :
    B.extract (B.patch P x hx) = x := by
  funext p
  rcases p with ⟨j, t⟩
  exact B.splice_address P x j t

theorem patch_extract {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) :
    B.patch Q (B.extract P) (B.extract_compatible h) = P := by
  apply PathCoordinates.ext
  funext s j
  let p : Point N := ⟨s, j⟩
  change B.splice Q (B.extract P) p = P.column p.1 p.2
  by_cases hon : B.OnBlock p
  · let a := B.localRank p hon
    let t := B.localTime p hon
    have hp : B.address a t = p := B.address_local p hon
    rw [← hp, B.splice_address]
    rfl
  · have hout : ¬ B.Inside p := by
      intro hIn
      exact hon ⟨hIn.1, hIn.2.1, hIn.2.2.1.le, hIn.2.2.2.le⟩
    rw [B.splice_outside Q (B.extract P) (B.extract_compatible h) p hout]
    exact (congrFun h ⟨p, hout⟩).symm

/-- The exact finite-support fiber for a fixed exterior. -/
noncomputable def fiberEquiv {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N) :
    {Q : PathCoordinates N // B.exterior Q = B.exterior P} ≃
      {x : RowBridge.Array m n N // RowBridge.Allowed 0 (B.data P) x} where
  toFun Q := ⟨B.extract Q.val, (B.compatible_iff_allowed P _).mp (B.extract_compatible Q.property)⟩
  invFun x :=
    let hx := (B.compatible_iff_allowed P x.val).mpr x.property
    ⟨B.patch P x.val hx, B.exterior_patch P x.val hx⟩
  left_inv Q := Subtype.ext (B.patch_extract Q.property)
  right_inv x := Subtype.ext (B.extract_patch P x.val
    ((B.compatible_iff_allowed P x.val).mpr x.property))

/-- Exterior coordinates of an actual domain-wall configuration. -/
def configurationExterior {N m n : ℕ} (B : Block N m n) (σ : Configuration N) :
    B.ExteriorPoint → Fin N :=
  B.exterior (Configuration.pathCoordinatesEquiv N σ)

noncomputable def configurationFiberEquiv {N m n : ℕ} (B : Block N m n) (σ : Configuration N) :
    {τ : Configuration N // B.configurationExterior τ = B.configurationExterior σ} ≃
      {x : RowBridge.Array m n N //
        RowBridge.Allowed 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) x} :=
  ((Configuration.pathCoordinatesEquiv N).subtypeEquiv fun _ => Iff.rfl).trans
    (B.fiberEquiv (Configuration.pathCoordinatesEquiv N σ))

/-- The finite exterior fiber in the Gibbs-conditioning interface. -/
noncomputable def configurationFiberFinset {N m n : ℕ} (B : Block N m n)
    (σ : Configuration N) : Finset (Configuration N) := by
  classical
  exact Gibbs.fiber B.configurationExterior (B.configurationExterior σ)

@[simp] theorem mem_configurationFiberFinset {N m n : ℕ} (B : Block N m n)
    (σ τ : Configuration N) :
    τ ∈ B.configurationFiberFinset σ ↔ B.configurationExterior τ = B.configurationExterior σ := by
  classical
  exact Gibbs.mem_fiber B.configurationExterior (B.configurationExterior σ) τ

/-- The exterior fiber as an actual finset, for use in the finite resampling
probability identity. -/
noncomputable def configurationFiberFinsetEquiv {N m n : ℕ} (B : Block N m n)
    (σ : Configuration N) :
    ↥(B.configurationFiberFinset σ) ≃
      ↥(Gibbs.compatibleArrays 0 (B.data (Configuration.pathCoordinatesEquiv N σ))) :=
  (Equiv.subtypeEquivRight (B.mem_configurationFiberFinset σ)).trans
    ((B.configurationFiberEquiv σ).trans (Equiv.subtypeEquivRight fun x =>
      (Gibbs.mem_compatibleArrays 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) x).symm))

@[simp] theorem configurationFiberFinsetEquiv_apply {N m n : ℕ} (B : Block N m n)
    (σ : Configuration N) (τ : ↥(B.configurationFiberFinset σ)) :
    (B.configurationFiberFinsetEquiv σ τ).val =
      B.extract (Configuration.pathCoordinatesEquiv N τ.val) :=
  rfl

theorem column_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (p : Point N) (hout : ¬ B.Inside p) :
    P.column p.1 p.2 = Q.column p.1 p.2 :=
  congrFun h ⟨p, hout⟩

/-- The bridge endpoints and wall masks and heights are fixed by the
exterior, including the lower wall's possible entry into the array. -/
theorem data_eq_of_exterior {N m n : ℕ} (B : Block N m n) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) : B.data P = B.data Q := by
  unfold data
  congr 1
  · exact funext (B.extract_start_eq_of_exterior h)
  · exact funext (B.extract_finish_eq_of_exterior h)
  · congr 1
    funext t
    by_cases hp : B.lowerRank < B.absRow t
    · simp only [dif_pos hp, B.lowerColumn_eq_of_exterior h t hp]
    · simp only [dif_neg hp]
  · congr 1
    funext t
    by_cases hp : 0 < B.firstRank
    · simp only [dif_pos hp, B.upperColumn_eq_of_exterior h t hp]
    · simp only [dif_neg hp]

end Block

end SixVertexJams.Resampling
