import SixVertexJams.Local
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace SixVertexJams

/-- Number of occupied columns strictly to the left of a column cut. -/
def prefixCount {N : ℕ} (S : Finset (Fin N)) (cut : Fin (N + 1)) : ℕ :=
  (S.filter fun col => col.val < cut.val).card

@[simp] theorem prefixCount_zero {N : ℕ} (S : Finset (Fin N)) :
    prefixCount S 0 = 0 := by
  simp [prefixCount]

@[simp] theorem prefixCount_last {N : ℕ} (S : Finset (Fin N)) :
    prefixCount S (Fin.last N) = S.card := by
  simp [prefixCount]

theorem prefixCount_succ {N : ℕ} (S : Finset (Fin N)) (col : Fin N) :
    prefixCount S col.succ = prefixCount S col.castSucc + if col ∈ S then 1 else 0 := by
  classical
  by_cases h : col ∈ S
  · have hset : S.filter (fun x => x.val < col.succ.val) =
        insert col (S.filter fun x => x.val < col.castSucc.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.val_succ, Fin.coe_castSucc]
      constructor
      · rintro ⟨hx, hxlt⟩
        by_cases heq : x.val = col.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hxlt⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hx, by omega⟩
    have hf : col ∉ S.filter (fun x => x.val < col.castSucc.val) := by simp
    unfold prefixCount
    rw [hset, Finset.card_insert_of_notMem hf, if_pos h]
  · have hset : S.filter (fun x => x.val < col.succ.val) =
        S.filter (fun x => x.val < col.castSucc.val) := by
      ext x
      simp only [Finset.mem_filter, Fin.val_succ, Fin.coe_castSucc]
      constructor
      · rintro ⟨hx, hxlt⟩
        have hne : x.val ≠ col.val := fun heq => h ((Fin.ext heq : x = col) ▸ hx)
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, hxlt⟩
        exact ⟨hx, by omega⟩
    unfold prefixCount
    rw [hset, if_neg h]; simp

/-- Rows of occupied vertical columns, with the interlacing condition expressed
by cumulative counts. The cut numbered `s` is immediately above row `s`
when rows are numbered from one. -/
@[ext] structure PathRows (N : ℕ) where
  occupied : Fin (N + 1) → Finset (Fin N)
  rowCard : ∀ cut, (occupied cut).card = cut.val
  stagger : ∀ (row : Fin N) (cut : Fin (N + 1)),
    prefixCount (occupied row.castSucc) cut ≤ prefixCount (occupied row.succ) cut ∧
    prefixCount (occupied row.succ) cut ≤ prefixCount (occupied row.castSucc) cut + 1

namespace Edges

/-- The set of occupied vertical edges at one row cut. -/
def occupiedColumns {N : ℕ} (E : Edges N) (cut : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun col => E.vertical cut col = true

@[simp] theorem mem_occupiedColumns {N : ℕ} (E : Edges N) (cut : Fin (N + 1))
    (col : Fin N) : col ∈ E.occupiedColumns cut ↔ E.vertical cut col = true := by
  simp [occupiedColumns]

private theorem occupiedColumns_indicator {N : ℕ} (E : Edges N) (cut : Fin (N + 1))
    (col : Fin N) : (if col ∈ E.occupiedColumns cut then 1 else 0) =
      (E.vertical cut col).toNat := by
  cases hcol : E.vertical cut col <;> simp [hcol, Bool.toNat]

theorem occupiedColumns_card {N : ℕ} (E : Edges N) (cut : Fin (N + 1)) :
    ((E.occupiedColumns cut).card : ℤ) = E.verticalCount cut := by
  have hsum : ∑ col ∈ E.occupiedColumns cut, (1 : ℤ) =
      ((E.occupiedColumns cut).card : ℤ) := by simp
  rw [← hsum]
  simp only [occupiedColumns, verticalCount, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro col _
  cases hcol : E.vertical cut col <;> simp [Bool.toNat]

/-- Cumulative ice conservation along a row. -/
theorem DomainWall.prefix_balance {N : ℕ} {E : Edges N} (h : E.DomainWall)
    (row : Fin N) (cut : Fin (N + 1)) :
    prefixCount (E.occupiedColumns row.succ) cut + (E.horizontal row cut).toNat =
      prefixCount (E.occupiedColumns row.castSucc) cut + 1 := by
  induction cut using Fin.induction with
  | zero => simp [h.west, Bool.toNat]
  | succ col ih =>
    have hx := h.ice row col
    change (E.horizontal row col.castSucc).toNat + (E.vertical row.castSucc col).toNat =
      (E.horizontal row col.succ).toNat + (E.vertical row.succ col).toNat at hx
    rw [prefixCount_succ, prefixCount_succ, occupiedColumns_indicator, occupiedColumns_indicator]
    omega

end Edges

namespace Configuration

def pathRows {N : ℕ} (σ : Configuration N) : PathRows N where
  occupied := σ.val.occupiedColumns
  rowCard := by
    intro cut
    have hc := σ.val.occupiedColumns_card cut
    rw [σ.property.verticalCount_eq cut] at hc
    exact_mod_cast hc
  stagger := by
    intro row cut
    have h := σ.property.prefix_balance row cut
    cases hh : σ.val.horizontal row cut <;> simp [hh, Bool.toNat] at h <;> omega

end Configuration

namespace PathRows

@[simp] theorem occupied_zero {N : ℕ} (P : PathRows N) : P.occupied 0 = ∅ :=
  Finset.card_eq_zero.mp (P.rowCard 0)

@[simp] theorem occupied_last {N : ℕ} (P : PathRows N) : P.occupied (Fin.last N) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [P.rowCard]
  simp

/-- Reconstruct the horizontal occupation from cumulative conservation, and
the vertical occupation from membership in the row set. -/
def edges {N : ℕ} (P : PathRows N) : Edges N :=
  (fun row cut =>
    decide (prefixCount (P.occupied row.succ) cut = prefixCount (P.occupied row.castSucc) cut),
   fun row col => decide (col ∈ P.occupied row))

theorem edges_prefix_balance {N : ℕ} (P : PathRows N) (row : Fin N) (cut : Fin (N + 1)) :
    prefixCount (P.occupied row.succ) cut + (P.edges.horizontal row cut).toNat =
      prefixCount (P.occupied row.castSucc) cut + 1 := by
  have h := P.stagger row cut
  by_cases heq : prefixCount (P.occupied row.succ) cut = prefixCount (P.occupied row.castSucc) cut
  · simp [edges, Edges.horizontal, heq, Bool.toNat]
  · simp [edges, Edges.horizontal, heq, Bool.toNat]
    omega

private theorem edges_vertical_toNat {N : ℕ} (P : PathRows N) (cut : Fin (N + 1))
    (col : Fin N) : (P.edges.vertical cut col).toNat = if col ∈ P.occupied cut then 1 else 0 := by
  by_cases h : col ∈ P.occupied cut <;> simp [edges, Edges.vertical, h, Bool.toNat]

theorem edges_domainWall {N : ℕ} (P : PathRows N) : P.edges.DomainWall := by
  constructor
  · intro row col
    change (P.edges.horizontal row col.castSucc).toNat + (P.edges.vertical row.castSucc col).toNat =
      (P.edges.horizontal row col.succ).toNat + (P.edges.vertical row.succ col).toNat
    have hprev := P.edges_prefix_balance row col.castSucc
    have hnext := P.edges_prefix_balance row col.succ
    rw [prefixCount_succ, prefixCount_succ, ← P.edges_vertical_toNat, ← P.edges_vertical_toNat] at hnext
    omega
  · intro row
    simp [edges, Edges.horizontal]
  · intro col
    simp [edges, Edges.vertical]
  · intro row
    simp [edges, Edges.horizontal, P.rowCard]
  · intro col
    simp [edges, Edges.vertical]

def configuration {N : ℕ} (P : PathRows N) : Configuration N :=
  ⟨P.edges, P.edges_domainWall⟩

@[simp] theorem configuration_pathRows {N : ℕ} (P : PathRows N) :
    P.configuration.pathRows = P := by
  ext cut col
  simp [Configuration.pathRows, configuration, edges, Edges.vertical]

end PathRows

namespace Configuration

@[simp] theorem pathRows_configuration {N : ℕ} (σ : Configuration N) :
    σ.pathRows.configuration = σ := by
  apply Subtype.ext
  apply Edges.eq_of_vertical_eq σ.pathRows.configuration.property σ.property
  funext cut col
  change decide (col ∈ σ.val.occupiedColumns cut) = σ.val.vertical cut col
  cases h : σ.val.vertical cut col <;> simp [h]

/-- Occupied columns in every row, with staggered interlacing, are equivalent
to domain-wall edge configurations. -/
def pathRowsEquiv (N : ℕ) : Configuration N ≃ PathRows N where
  toFun := pathRows
  invFun := PathRows.configuration
  left_inv := pathRows_configuration
  right_inv := PathRows.configuration_pathRows

end Configuration

theorem prefixCount_mono {N : ℕ} (S : Finset (Fin N)) : Monotone (prefixCount S) := by
  intro a b hab
  exact Finset.card_le_card (by
    intro col hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, lt_of_lt_of_le hc.2 hab⟩)

private def belowIndex {k : ℕ} (j : Fin k) : Fin j.val ↪ Fin k :=
  ⟨Fin.castLE (Nat.le_of_lt j.isLt), fun _ _ h => Fin.ext (congrArg (fun a : Fin k => a.val) h)⟩

/-- The number of elements before an element in the sorted columns is its
zero-based rank. -/
theorem prefixCount_at_orderEmbOfFin {N k : ℕ} (S : Finset (Fin N))
    (hS : S.card = k) (j : Fin k) :
    prefixCount S (S.orderEmbOfFin hS j).castSucc = j.val := by
  let emb := S.orderEmbOfFin hS
  have hset : S.filter (fun col => col.val < (emb j).val) =
      Finset.univ.map ((belowIndex j).trans emb.toEmbedding) := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hj⟩
      obtain ⟨a, ha⟩ : ∃ a, emb a = col :=
        (show col ∈ Set.range emb from (S.range_orderEmbOfFin hS).symm ▸ hc)
      have haj : a < j := emb.lt_iff_lt.mp (by rw [ha]; exact hj)
      refine ⟨⟨a.val, haj⟩, ?_⟩
      exact ha
    · rintro ⟨a, rfl⟩
      have hbelow : belowIndex j a < j := a.isLt
      exact ⟨S.orderEmbOfFin_mem hS _, emb.strictMono hbelow⟩
  change (S.filter (fun col => col.val < (emb j).val)).card = j.val
  rw [hset, Finset.card_map]
  simp

theorem orderEmbOfFin_lt_cut_iff {N k : ℕ} (S : Finset (Fin N))
    (hS : S.card = k) (j : Fin k) (cut : Fin (N + 1)) :
    (S.orderEmbOfFin hS j).val < cut.val ↔ j.val < prefixCount S cut := by
  let x := S.orderEmbOfFin hS j
  have hbefore : prefixCount S x.castSucc = j.val := prefixCount_at_orderEmbOfFin S hS j
  have hafter : prefixCount S x.succ = j.val + 1 := by
    rw [prefixCount_succ, hbefore, if_pos (S.orderEmbOfFin_mem hS j)]
  change x.val < cut.val ↔ j.val < prefixCount S cut
  constructor
  · intro hlt
    have hle : x.succ ≤ cut := hlt
    have hmono := prefixCount_mono S hle
    omega
  · intro hlt
    by_contra! hge
    have hle : cut ≤ x.castSucc := hge
    have hmono := prefixCount_mono S hle
    omega

namespace PathRows

/-- The occupied column at the given ascending rank. -/
def ascendingColumn {N : ℕ} (P : PathRows N) (cut : Fin (N + 1)) (j : Fin cut.val) : Fin N :=
  (P.occupied cut).orderEmbOfFin (P.rowCard cut) j

/-- The occupied column at the given path rank from the south-east.
Both the column and the rank use zero-based indexing. -/
def pathColumn {N : ℕ} (P : PathRows N) (cut : Fin (N + 1)) (j : Fin cut.val) : Fin N :=
  P.ascendingColumn cut j.rev

theorem pathColumn_mem {N : ℕ} (P : PathRows N) (cut : Fin (N + 1)) (j : Fin cut.val) :
    P.pathColumn cut j ∈ P.occupied cut :=
  Finset.orderEmbOfFin_mem _ _ _

theorem pathColumn_strictAnti {N : ℕ} (P : PathRows N) (cut : Fin (N + 1)) :
    StrictAnti (P.pathColumn cut) := by
  intro i j hij
  exact ((P.occupied cut).orderEmbOfFin (P.rowCard cut)).strictMono (Fin.rev_lt_rev.mpr hij)

theorem ascendingColumn_stagger {N : ℕ} (P : PathRows N) (row : Fin N) (j : Fin row.val) :
    P.ascendingColumn row.succ j.castSucc ≤ P.ascendingColumn row.castSucc j ∧
    P.ascendingColumn row.castSucc j ≤ P.ascendingColumn row.succ j.succ := by
  constructor
  · by_contra! hbad
    let cut := (P.ascendingColumn row.succ j.castSucc).castSucc
    have hbefore : prefixCount (P.occupied row.succ) cut = j.val :=
      prefixCount_at_orderEmbOfFin _ (P.rowCard row.succ) j.castSucc
    have hlower : j.val < prefixCount (P.occupied row.castSucc) cut :=
      (orderEmbOfFin_lt_cut_iff _ (P.rowCard row.castSucc) j cut).mp hbad
    have hst := (P.stagger row cut).1
    omega
  · by_contra! hbad
    let cut := (P.ascendingColumn row.castSucc j).castSucc
    have hbefore : prefixCount (P.occupied row.castSucc) cut = j.val :=
      prefixCount_at_orderEmbOfFin _ (P.rowCard row.castSucc) j
    have hupper : j.val + 1 < prefixCount (P.occupied row.succ) cut :=
      (orderEmbOfFin_lt_cut_iff _ (P.rowCard row.succ) j.succ cut).mp hbad
    have hst := (P.stagger row cut).2
    omega

/-- Along a given path the column can move only to the east. The next path
can reach the preceding path's old column but cannot cross it. -/
theorem pathColumn_stagger {N : ℕ} (P : PathRows N) (row : Fin N) (j : Fin row.val) :
    P.pathColumn row.succ j.succ ≤ P.pathColumn row.castSucc j ∧
    P.pathColumn row.castSucc j ≤ P.pathColumn row.succ j.castSucc := by
  simpa only [pathColumn, Fin.rev_succ, Fin.rev_castSucc] using P.ascendingColumn_stagger row j.rev

theorem pathColumn_last {N : ℕ} (P : PathRows N) (j : Fin N) :
    P.pathColumn (Fin.last N) j = j.rev := by
  unfold pathColumn ascendingColumn
  have h := Finset.orderEmbOfFin_unique (f := (id : Fin N → Fin N)) (P.rowCard (Fin.last N))
    (fun x => by simp) strictMono_id
  exact congrFun h.symm j.rev

/-- The outermost path's column immediately above the given zero-based row. -/
def outermostColumn {N : ℕ} (P : PathRows N) (row : Fin N) : Fin N :=
  P.pathColumn row.succ ⟨0, Nat.succ_pos row.val⟩

theorem outermostColumn_monotone {N : ℕ} (P : PathRows N) : Monotone P.outermostColumn := by
  cases N with
  | zero =>
    intro row
    exact Fin.elim0 row
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro row
    have h := (P.pathColumn_stagger row.succ ⟨0, Nat.succ_pos row.val⟩).2
    exact h

/-- The paper's one-based column of the outermost path. -/
def outermostPosition {N : ℕ} (P : PathRows N) (row : Fin N) : ℕ :=
  (P.outermostColumn row).val + 1

theorem outermostPosition_bounds {N : ℕ} (P : PathRows N) (row : Fin N) :
    1 ≤ P.outermostPosition row ∧ P.outermostPosition row ≤ N :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), (P.outermostColumn row).isLt⟩

theorem outermostPosition_monotone {N : ℕ} (P : PathRows N) : Monotone P.outermostPosition :=
  fun _ _ h => Nat.succ_le_succ (P.outermostColumn_monotone h)

end PathRows

theorem prefixCount_le_card {N : ℕ} (S : Finset (Fin N)) (cut : Fin (N + 1)) :
    prefixCount S cut ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Interlacing of ascending ranks implies the two cumulative-count
inequalities. -/
theorem prefixStagger_of_ascendingStagger {N k : ℕ} (lower upper : Finset (Fin N))
    (hLower : lower.card = k) (hUpper : upper.card = k + 1)
    (h : ∀ j : Fin k, upper.orderEmbOfFin hUpper j.castSucc ≤ lower.orderEmbOfFin hLower j ∧
      lower.orderEmbOfFin hLower j ≤ upper.orderEmbOfFin hUpper j.succ)
    (cut : Fin (N + 1)) :
    prefixCount lower cut ≤ prefixCount upper cut ∧
      prefixCount upper cut ≤ prefixCount lower cut + 1 := by
  have hLowerBound : prefixCount lower cut ≤ k := hLower ▸ prefixCount_le_card lower cut
  have hUpperBound : prefixCount upper cut ≤ k + 1 := hUpper ▸ prefixCount_le_card upper cut
  constructor
  · by_contra! hbad
    let j : Fin k := ⟨prefixCount upper cut, by omega⟩
    have hlo := (orderEmbOfFin_lt_cut_iff lower hLower j cut).mpr hbad
    have hup : (upper.orderEmbOfFin hUpper j.castSucc).val < cut.val := lt_of_le_of_lt (h j).1 hlo
    have hlt := (orderEmbOfFin_lt_cut_iff upper hUpper j.castSucc cut).mp hup
    exact Nat.lt_irrefl _ hlt
  · by_contra! hbad
    let j : Fin k := ⟨prefixCount lower cut, by omega⟩
    have hup := (orderEmbOfFin_lt_cut_iff upper hUpper j.succ cut).mpr hbad
    have hlo : (lower.orderEmbOfFin hLower j).val < cut.val := lt_of_le_of_lt (h j).2 hup
    have hlt := (orderEmbOfFin_lt_cut_iff lower hLower j cut).mp hlo
    exact Nat.lt_irrefl _ hlt

/-- The path-coordinate form of a monotone triangle. Paths are numbered in
descending order of column, beginning with rank zero. -/
@[ext] structure PathCoordinates (N : ℕ) where
  column : (cut : Fin (N + 1)) → Fin cut.val → Fin N
  strictAnti_column : ∀ cut, StrictAnti (column cut)
  stagger : ∀ (row : Fin N) (j : Fin row.val),
    column row.succ j.succ ≤ column row.castSucc j ∧
    column row.castSucc j ≤ column row.succ j.castSucc

namespace PathRows

def pathCoordinates {N : ℕ} (P : PathRows N) : PathCoordinates N :=
  ⟨P.pathColumn, P.pathColumn_strictAnti, P.pathColumn_stagger⟩

end PathRows

namespace PathCoordinates

def occupied {N : ℕ} (P : PathCoordinates N) (cut : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.image (P.column cut)

theorem rowCard {N : ℕ} (P : PathCoordinates N) (cut : Fin (N + 1)) :
    (P.occupied cut).card = cut.val := by
  unfold occupied
  rw [Finset.card_image_of_injective _ (P.strictAnti_column cut).injective]
  simp

theorem ascendingColumn_eq {N : ℕ} (P : PathCoordinates N) (cut : Fin (N + 1))
    (j : Fin cut.val) :
    (P.occupied cut).orderEmbOfFin (P.rowCard cut) j = P.column cut j.rev := by
  symm
  apply congrFun (Finset.orderEmbOfFin_unique (P.rowCard cut) ?_ ?_) j
  · intro a
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a.rev)
  · intro i j hij
    exact P.strictAnti_column cut (Fin.rev_lt_rev.mpr hij)

def pathRows {N : ℕ} (P : PathCoordinates N) : PathRows N where
  occupied := P.occupied
  rowCard := P.rowCard
  stagger := by
    intro row cut
    apply prefixStagger_of_ascendingStagger _ _ (P.rowCard row.castSucc) (P.rowCard row.succ) _ cut
    intro j
    change Fin row.val at j
    constructor
    · calc
        _ = P.column row.succ j.rev.succ :=
          (P.ascendingColumn_eq row.succ j.castSucc).trans
            (congrArg (P.column row.succ) (Fin.rev_castSucc j))
        _ ≤ P.column row.castSucc j.rev := (P.stagger row j.rev).1
        _ = _ := (P.ascendingColumn_eq row.castSucc j).symm
    · calc
        _ = P.column row.castSucc j.rev := P.ascendingColumn_eq row.castSucc j
        _ ≤ P.column row.succ j.rev.castSucc := (P.stagger row j.rev).2
        _ = _ := (congrArg (P.column row.succ) (Fin.rev_succ j).symm).trans
          (P.ascendingColumn_eq row.succ j.succ).symm

@[simp] theorem pathRows_pathCoordinates {N : ℕ} (P : PathCoordinates N) :
    P.pathRows.pathCoordinates = P := by
  apply PathCoordinates.ext
  funext cut j
  change (P.occupied cut).orderEmbOfFin (P.rowCard cut) j.rev = P.column cut j
  rw [P.ascendingColumn_eq, Fin.rev_rev]

end PathCoordinates

namespace PathRows

@[simp] theorem pathCoordinates_pathRows {N : ℕ} (P : PathRows N) :
    P.pathCoordinates.pathRows = P := by
  ext cut col
  change col ∈ Finset.univ.image (P.pathColumn cut) ↔ col ∈ P.occupied cut
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact P.pathColumn_mem cut j
  · intro hcol
    obtain ⟨j, hj⟩ : ∃ j, P.ascendingColumn cut j = col :=
      (show col ∈ Set.range ((P.occupied cut).orderEmbOfFin (P.rowCard cut)) from
        (Finset.range_orderEmbOfFin (P.occupied cut) (P.rowCard cut)).symm ▸ hcol)
    exact ⟨j.rev, by simpa only [pathColumn, Fin.rev_rev] using hj⟩

def pathCoordinatesEquiv (N : ℕ) : PathRows N ≃ PathCoordinates N where
  toFun := pathCoordinates
  invFun := PathCoordinates.pathRows
  left_inv := pathCoordinates_pathRows
  right_inv := PathCoordinates.pathRows_pathCoordinates

end PathRows

namespace Configuration

/-- The bijection between ice configurations and the staggered
coordinates of their up-right paths. -/
def pathCoordinatesEquiv (N : ℕ) : Configuration N ≃ PathCoordinates N :=
  (pathRowsEquiv N).trans (PathRows.pathCoordinatesEquiv N)

end Configuration

namespace PathRows

/-- A horizontal edge belongs to a path when it is no farther east than the
path's exit column and lies strictly east of its entrance column. The new
path (ascending rank zero) enters from the west boundary. -/
def horizontalUsed {N : ℕ} (P : PathRows N) (row : Fin N)
    (rank : Fin row.succ.val) (cut : Fin (N + 1)) : Prop :=
  cut.val ≤ (P.ascendingColumn row.succ rank).val ∧
    ∀ previous : Fin row.val, previous.succ = rank →
      (P.ascendingColumn row.castSucc previous).val < cut.val

theorem horizontalUsed_iff_prefix {N : ℕ} (P : PathRows N) (row : Fin N)
    (rank : Fin row.succ.val) (cut : Fin (N + 1)) :
    P.horizontalUsed row rank cut ↔
      prefixCount (P.occupied row.castSucc) cut = rank.val ∧
      prefixCount (P.occupied row.succ) cut = rank.val := by
  have hstagger := (P.stagger row cut).1
  have hUpper := orderEmbOfFin_lt_cut_iff _ (P.rowCard row.succ) rank cut
  constructor
  · intro hused
    have hUp : prefixCount (P.occupied row.succ) cut ≤ rank.val := by
      apply Nat.le_of_not_gt
      exact fun hl => (Nat.not_lt.mpr hused.1) (hUpper.mpr hl)
    have hLow : rank.val ≤ prefixCount (P.occupied row.castSucc) cut := by
      by_cases hz : rank.val = 0
      · simp [hz]
      · let previous : Fin row.val := ⟨rank.val - 1, by
          have hrank : rank.val < row.val + 1 := rank.isLt
          omega⟩
        have hprev : previous.succ = rank := by
          apply Fin.ext
          change rank.val - 1 + 1 = rank.val
          omega
        have hLeft := (orderEmbOfFin_lt_cut_iff _ (P.rowCard row.castSucc) previous cut).mp
          (hused.2 previous hprev)
        change rank.val - 1 < prefixCount (P.occupied row.castSucc) cut at hLeft
        omega
    omega
  · rintro ⟨hLow, hUp⟩
    constructor
    · apply Nat.le_of_not_gt
      intro hlt
      have h := hUpper.mp hlt
      omega
    · intro previous hprev
      apply (orderEmbOfFin_lt_cut_iff _ (P.rowCard row.castSucc) previous cut).mpr
      have heq := congrArg (fun i : Fin row.succ.val => i.val) hprev
      change previous.val + 1 = rank.val at heq
      omega

theorem horizontal_eq_true_iff_existsUnique_path {N : ℕ} (P : PathRows N)
    (row : Fin N) (cut : Fin (N + 1)) :
    P.edges.horizontal row cut = true ↔ ∃! rank, P.horizontalUsed row rank cut := by
  change decide (prefixCount (P.occupied row.succ) cut = prefixCount (P.occupied row.castSucc) cut)
      = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro heq
    let rank : Fin row.succ.val := ⟨prefixCount (P.occupied row.castSucc) cut, by
      have h := prefixCount_le_card (P.occupied row.castSucc) cut
      rw [P.rowCard] at h
      exact Nat.lt_succ_of_le h⟩
    refine ⟨rank, (P.horizontalUsed_iff_prefix row rank cut).mpr ⟨rfl, heq⟩, ?_⟩
    intro other hother
    exact Fin.ext ((P.horizontalUsed_iff_prefix row other cut).mp hother).1.symm
  · rintro ⟨rank, hused, _⟩
    rcases (P.horizontalUsed_iff_prefix row rank cut).mp hused with ⟨hLow, hUp⟩
    exact hUp.trans hLow.symm

theorem horizontalUsed_new_path {N : ℕ} (P : PathRows N) (row : Fin N)
    (cut : Fin (N + 1)) :
    P.horizontalUsed row ⟨0, Nat.succ_pos row.val⟩ cut ↔
      cut.val ≤ (P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩).val := by
  constructor
  · exact And.left
  · exact fun h => ⟨h, fun previous hprevious => False.elim (Fin.succ_ne_zero previous hprevious)⟩

theorem horizontalUsed_old_path {N : ℕ} (P : PathRows N) (row : Fin N)
    (previous : Fin row.val) (cut : Fin (N + 1)) :
    P.horizontalUsed row previous.succ cut ↔
      (P.ascendingColumn row.castSucc previous).val < cut.val ∧
      cut.val ≤ (P.ascendingColumn row.succ previous.succ).val := by
  constructor
  · intro h
    exact ⟨h.2 previous rfl, h.1⟩
  · rintro ⟨hLeft, hRight⟩
    exact ⟨hRight, fun other heq => (Fin.succ_inj.mp heq).symm ▸ hLeft⟩

@[simp] theorem outermostPosition_last {n : ℕ} (P : PathRows (n + 1)) :
    P.outermostPosition (Fin.last n) = n + 1 := by
  change (P.pathColumn (Fin.last (n + 1)) (0 : Fin (n + 1))).val + 1 = n + 1
  rw [pathColumn_last, Fin.rev_zero]
  rfl

end PathRows

namespace Configuration

/-- Each occupied horizontal edge is traversed by exactly one path segment. -/
theorem horizontal_eq_true_iff_existsUnique_path {N : ℕ} (σ : Configuration N)
    (row : Fin N) (cut : Fin (N + 1)) :
    σ.val.horizontal row cut = true ↔ ∃! rank, σ.pathRows.horizontalUsed row rank cut := by
  have h := σ.pathRows.horizontal_eq_true_iff_existsUnique_path row cut
  have he := congrArg (fun τ : Configuration N => τ.val.horizontal row cut)
    (pathRows_configuration σ)
  change σ.pathRows.edges.horizontal row cut = σ.val.horizontal row cut at he
  rw [he] at h
  exact h

end Configuration

namespace PathRows

@[simp] theorem edges_vertical_eq_true {N : ℕ} (P : PathRows N) (cut : Fin (N + 1))
    (col : Fin N) : P.edges.vertical cut col = true ↔ col ∈ P.occupied cut := by
  simp [edges, Edges.vertical]

theorem edges_horizontal_eq_true {N : ℕ} (P : PathRows N) (row : Fin N)
    (cut : Fin (N + 1)) :
    P.edges.horizontal row cut = true ↔
      prefixCount (P.occupied row.succ) cut = prefixCount (P.occupied row.castSucc) cut := by
  simp [edges, Edges.horizontal]

theorem exists_ascendingColumn_of_mem {N : ℕ} (P : PathRows N) (cut : Fin (N + 1))
    {col : Fin N} (hcol : col ∈ P.occupied cut) :
    ∃ j, P.ascendingColumn cut j = col := by
  exact (show col ∈ Set.range ((P.occupied cut).orderEmbOfFin (P.rowCard cut)) from
    (Finset.range_orderEmbOfFin (P.occupied cut) (P.rowCard cut)).symm ▸ hcol)

theorem full_iff_ascendingContact {N : ℕ} (P : PathRows N) (row col : Fin N) :
    P.edges.occupation row col = Vertex.full.occupation ↔
      ∃ j : Fin row.val,
        P.ascendingColumn row.castSucc j = col ∧ P.ascendingColumn row.succ j.castSucc = col := by
  constructor
  · intro hfull
    have hSouth : P.edges.vertical row.castSucc col = true := congrArg Occupation.south hfull
    have hNorth : P.edges.vertical row.succ col = true := congrArg Occupation.north hfull
    have hWest : P.edges.horizontal row col.castSucc = true := congrArg Occupation.west hfull
    obtain ⟨j, hj⟩ := P.exists_ascendingColumn_of_mem row.castSucc
      ((P.edges_vertical_eq_true row.castSucc col).mp hSouth)
    obtain ⟨i, hi⟩ := P.exists_ascendingColumn_of_mem row.succ
      ((P.edges_vertical_eq_true row.succ col).mp hNorth)
    have hLo := prefixCount_at_orderEmbOfFin _ (P.rowCard row.castSucc) j
    have hUp := prefixCount_at_orderEmbOfFin _ (P.rowCard row.succ) i
    change prefixCount (P.occupied row.castSucc) (P.ascendingColumn row.castSucc j).castSucc
      = j.val at hLo
    change prefixCount (P.occupied row.succ) (P.ascendingColumn row.succ i).castSucc
      = i.val at hUp
    rw [hj] at hLo
    rw [hi] at hUp
    have hWestPrefix := (P.edges_horizontal_eq_true row col.castSucc).mp hWest
    have hRank : i = j.castSucc := Fin.ext (hUp.symm.trans (hWestPrefix.trans hLo))
    exact ⟨j, hj, hRank ▸ hi⟩
  · rintro ⟨j, hLo, hUp⟩
    have hSouth : col ∈ P.occupied row.castSucc := hLo ▸ (Finset.orderEmbOfFin_mem _ _ j)
    have hNorth : col ∈ P.occupied row.succ := hUp ▸ (Finset.orderEmbOfFin_mem _ _ j.castSucc)
    have hPrevPrefixLo := prefixCount_at_orderEmbOfFin _ (P.rowCard row.castSucc) j
    have hPrevPrefixUp := prefixCount_at_orderEmbOfFin _ (P.rowCard row.succ) j.castSucc
    change prefixCount (P.occupied row.castSucc) (P.ascendingColumn row.castSucc j).castSucc
      = j.val at hPrevPrefixLo
    change prefixCount (P.occupied row.succ) (P.ascendingColumn row.succ j.castSucc).castSucc
      = j.val at hPrevPrefixUp
    rw [hLo] at hPrevPrefixLo
    rw [hUp] at hPrevPrefixUp
    have hWest : P.edges.horizontal row col.castSucc = true :=
      (P.edges_horizontal_eq_true row col.castSucc).mpr (hPrevPrefixUp.trans hPrevPrefixLo.symm)
    have hEast : P.edges.horizontal row col.succ = true := by
      apply (P.edges_horizontal_eq_true row col.succ).mpr
      rw [prefixCount_succ, prefixCount_succ, hPrevPrefixUp, hPrevPrefixLo,
        if_pos hNorth, if_pos hSouth]
    change Occupation.mk (P.edges.horizontal row col.castSucc) (P.edges.vertical row.castSucc col)
      (P.edges.horizontal row col.succ) (P.edges.vertical row.succ col) = Occupation.mk true true true true
    rw [hWest, hEast, (P.edges_vertical_eq_true row.castSucc col).mpr hSouth,
      (P.edges_vertical_eq_true row.succ col).mpr hNorth]

/-- The full state is exactly a contact between a path entering from the south
and the next path entering from the west, as in (2.2). -/
theorem full_iff_contact {N : ℕ} (P : PathRows N) (row col : Fin N) :
    P.edges.occupation row col = Vertex.full.occupation ↔
      ∃ j : Fin row.val,
        P.pathColumn row.castSucc j = col ∧ P.pathColumn row.succ j.succ = col := by
  rw [P.full_iff_ascendingContact row col]
  constructor <;> rintro ⟨j, hLo, hUp⟩ <;> refine ⟨j.rev, ?_, ?_⟩ <;>
    first | simpa only [pathColumn, Fin.rev_succ, Fin.rev_rev] using hLo
          | simpa only [pathColumn, Fin.rev_succ, Fin.rev_rev] using hUp

end PathRows

namespace Configuration

theorem full_iff_contact {N : ℕ} (σ : Configuration N) (row col : Fin N) :
    σ.val.occupation row col = Vertex.full.occupation ↔
      ∃ j : Fin row.val,
        σ.pathRows.pathColumn row.castSucc j = col ∧ σ.pathRows.pathColumn row.succ j.succ = col := by
  have h := σ.pathRows.full_iff_contact row col
  have he := congrArg (fun τ : Configuration N => τ.val.occupation row col)
    (pathRows_configuration σ)
  change σ.pathRows.edges.occupation row col = σ.val.occupation row col at he
  rw [he] at h
  exact h

end Configuration

namespace Vertex

noncomputable def normalizedWeight (W : Weights) (v : Vertex) : ℝ := v.weight W / W.a

@[simp] theorem normalizedWeight_empty (W : Weights) : normalizedWeight W .empty = 1 := by
  simp [normalizedWeight, ne_of_gt W.a_pos]

@[simp] theorem normalizedWeight_full (W : Weights) : normalizedWeight W .full = 1 := by
  simp [normalizedWeight, ne_of_gt W.a_pos]

@[simp] theorem normalizedWeight_horizontal (W : Weights) :
    normalizedWeight W .horizontal = W.straightRatio := rfl

@[simp] theorem normalizedWeight_vertical (W : Weights) :
    normalizedWeight W .vertical = W.straightRatio := rfl

@[simp] theorem normalizedWeight_westToNorth (W : Weights) :
    normalizedWeight W .westToNorth = W.turnRatio := rfl

@[simp] theorem normalizedWeight_southToEast (W : Weights) :
    normalizedWeight W .southToEast = W.turnRatio := rfl

end Vertex

/-- The isolated local state of a path entering its first row from the west. -/
def newSegmentVertex {N : ℕ} (exit col : Fin N) : Vertex :=
  if col < exit then .horizontal else if col = exit then .westToNorth else .empty

/-- The isolated local state of a path entering its row from the south. -/
def oldSegmentVertex {N : ℕ} (entry exit col : Fin N) : Vertex :=
  if entry = exit then
    if col = entry then .vertical else .empty
  else if col = entry then .southToEast
  else if col = exit then .westToNorth
  else if entry < col ∧ col < exit then .horizontal
  else .empty

private theorem prefixCount_univ_castSucc {N : ℕ} (col : Fin N) :
    prefixCount (Finset.univ : Finset (Fin N)) col.castSucc = col.val := by
  have hCard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hEmb := Finset.orderEmbOfFin_unique (f := (id : Fin N → Fin N)) hCard
    Finset.mem_univ strictMono_id
  simpa only [← hEmb, id_eq] using prefixCount_at_orderEmbOfFin Finset.univ hCard col

private theorem card_betweenColumns {N : ℕ} {entry exit : Fin N} (h : entry < exit) :
    (Finset.univ.filter fun col => entry < col ∧ col < exit).card =
      exit.val - (entry.val + 1) := by
  have hEq : (Finset.univ.filter fun col => entry < col ∧ col < exit) =
      (Finset.univ.filter fun col : Fin N => col.val < exit.val) \
        (Finset.univ.filter fun col : Fin N => col.val < entry.val + 1) := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hEq, Finset.card_sdiff_of_subset]
  · change prefixCount Finset.univ exit.castSucc - prefixCount Finset.univ entry.succ = _
    rw [prefixCount_univ_castSucc, prefixCount_succ, prefixCount_univ_castSucc,
      if_pos (Finset.mem_univ entry)]
  · intro col hcol
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol ⊢
    omega

/-- The normalized first-row weight of a path entering from the west. -/
theorem newSegment_weight {N : ℕ} (W : Weights) (exit : Fin N) :
    (∏ col, Vertex.normalizedWeight W (newSegmentVertex exit col)) =
      W.straightRatio ^ exit.val * W.turnRatio := by
  have hpart (col : Fin N) : Vertex.normalizedWeight W (newSegmentVertex exit col) =
      (if col < exit then W.straightRatio else 1) * (if col = exit then W.turnRatio else 1) := by
    rcases lt_trichotomy col exit with h | rfl | h
    · simp [newSegmentVertex, h, ne_of_lt h]
    · simp [newSegmentVertex]
    · simp [newSegmentVertex, not_lt.mpr h.le, ne_of_gt h]
  simp_rw [hpart]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq',
    Finset.prod_ite (fun _ : Fin N => W.straightRatio) (fun _ => (1 : ℝ)),
    Finset.prod_const, Finset.prod_const_one, mul_one]
  change W.straightRatio ^ prefixCount Finset.univ exit.castSucc * W.turnRatio = _
  rw [prefixCount_univ_castSucc]

/-- The normalized productive-row weight of a path entering from the south,
with the value and the isolated local cases in (2.1). -/
theorem oldSegment_weight {N : ℕ} (W : Weights) {entry exit : Fin N} (h : entry ≤ exit) :
    (∏ col, Vertex.normalizedWeight W (oldSegmentVertex entry exit col)) =
      rowWeight W (exit.val - entry.val) := by
  rcases h.eq_or_lt with rfl | hlt
  · have hpart (col : Fin N) : Vertex.normalizedWeight W (oldSegmentVertex entry entry col) =
        if col = entry then W.straightRatio else 1 := by
      by_cases hc : col = entry <;> simp [oldSegmentVertex, hc]
    simp_rw [hpart]
    rw [Fintype.prod_ite_eq']
    simp
  · have hpart (col : Fin N) : Vertex.normalizedWeight W (oldSegmentVertex entry exit col) =
        (if col = entry then W.turnRatio else 1) * (if col = exit then W.turnRatio else 1) *
          (if entry < col ∧ col < exit then W.straightRatio else 1) := by
      by_cases hEntry : col = entry
      · subst col
        simp [oldSegmentVertex, hlt.ne]
      · by_cases hExit : col = exit
        · subst col
          simp [oldSegmentVertex, hlt.ne, hEntry]
        · by_cases hmid : entry < col ∧ col < exit <;>
            simp [oldSegmentVertex, hlt.ne, hEntry, hExit, hmid]
    simp_rw [hpart]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
      Fintype.prod_ite_eq',
      Finset.prod_ite (fun _ : Fin N => W.straightRatio) (fun _ => (1 : ℝ)), Finset.prod_const,
      Finset.prod_const_one, mul_one, card_betweenColumns hlt]
    have hdiff : exit.val - entry.val = (exit.val - (entry.val + 1)) + 1 := by omega
    rw [hdiff, rowWeight_succ, pow_two]

theorem newSegment_occupation {N : ℕ} (exit col : Fin N) :
    (newSegmentVertex exit col).occupation =
      ⟨decide (col ≤ exit), false, decide (col < exit), decide (col = exit)⟩ := by
  rcases lt_trichotomy col exit with h | rfl | h
  · simp [newSegmentVertex, Vertex.occupation, h, h.le, h.ne]
  · simp [newSegmentVertex, Vertex.occupation]
  · simp [newSegmentVertex, Vertex.occupation, h.not_ge, h.ne', not_lt.mpr h.le]

theorem oldSegment_occupation {N : ℕ} {entry exit : Fin N} (h : entry ≤ exit) (col : Fin N) :
    (oldSegmentVertex entry exit col).occupation =
      ⟨decide (entry < col ∧ col ≤ exit), decide (col = entry),
       decide (entry ≤ col ∧ col < exit), decide (col = exit)⟩ := by
  rcases h.eq_or_lt with rfl | hlt
  · rcases lt_trichotomy col entry with hc | rfl | hc
    · simp [oldSegmentVertex, Vertex.occupation, hc.not_ge, hc.ne, not_lt.mpr hc.le]
    · simp [oldSegmentVertex, Vertex.occupation]
    · simp [oldSegmentVertex, Vertex.occupation, hc.not_ge, hc.ne', not_lt.mpr hc.le]
  · rcases lt_trichotomy col entry with hc | rfl | hc
    · have hExit := lt_trans hc hlt
      simp [oldSegmentVertex, Vertex.occupation, hlt.ne, hc.ne, hExit.ne,
        hc.not_ge, not_lt.mpr hc.le]
    · simp [oldSegmentVertex, Vertex.occupation, hlt, hlt.ne]
    · rcases lt_trichotomy col exit with he | rfl | he
      · simp [oldSegmentVertex, Vertex.occupation, hlt.ne, hc, hc.le, hc.ne', he, he.le, he.ne]
      · simp [oldSegmentVertex, Vertex.occupation, hlt, hlt.le, hlt.ne, hlt.ne']
      · simp [oldSegmentVertex, Vertex.occupation, hlt.ne, hc, hc.ne', he.ne',
          he.not_ge, not_lt.mpr he.le]

namespace PathRows

/-- The state contributed by one path before any two contacts are merged
into full vertices. The rank in this row increases with the column. -/
def vertexPart {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) : Vertex :=
  Fin.cases (newSegmentVertex (P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩) col)
    (fun j => oldSegmentVertex (P.ascendingColumn row.castSucc j) (P.ascendingColumn row.succ j.succ) col)
    rank

theorem vertexPart_ne_full {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) :
    P.vertexPart row col rank ≠ .full := by
  change Fin (row.val + 1) at rank
  refine Fin.cases ?_ (fun j => ?_) rank
  · simp only [vertexPart, Fin.cases_zero, newSegmentVertex]
    split_ifs <;> decide
  · simp only [vertexPart, Fin.cases_succ, oldSegmentVertex]
    split_ifs <;> decide

theorem vertexPart_west {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) :
    (P.vertexPart row col rank).occupation.west = true ↔ P.horizontalUsed row rank col.castSucc := by
  change Fin (row.val + 1) at rank
  refine Fin.cases ?_ (fun j => ?_) rank
  · rw [vertexPart, Fin.cases_zero, newSegment_occupation]
    change decide (col ≤ P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩) = true ↔
      P.horizontalUsed row ⟨0, Nat.succ_pos row.val⟩ col.castSucc
    rw [P.horizontalUsed_new_path]
    simp only [decide_eq_true_eq]
    rfl
  · rw [vertexPart, Fin.cases_succ, oldSegment_occupation (P.ascendingColumn_stagger row j).2,
      P.horizontalUsed_old_path]
    simp only [decide_eq_true_eq]
    rfl

theorem vertexPart_east {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) :
    (P.vertexPart row col rank).occupation.east = true ↔ P.horizontalUsed row rank col.succ := by
  change Fin (row.val + 1) at rank
  refine Fin.cases ?_ (fun j => ?_) rank
  · rw [vertexPart, Fin.cases_zero, newSegment_occupation]
    change decide (col < P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩) = true ↔
      P.horizontalUsed row ⟨0, Nat.succ_pos row.val⟩ col.succ
    rw [P.horizontalUsed_new_path]
    simp only [decide_eq_true_eq]
    exact Nat.succ_le_iff.symm
  · rw [vertexPart, Fin.cases_succ, oldSegment_occupation (P.ascendingColumn_stagger row j).2,
      P.horizontalUsed_old_path]
    simp only [decide_eq_true_eq, Fin.val_succ, Fin.le_def, Fin.lt_def]
    omega

theorem vertexPart_north {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) :
    (P.vertexPart row col rank).occupation.north = true ↔ P.ascendingColumn row.succ rank = col := by
  change Fin (row.val + 1) at rank
  refine Fin.cases ?_ (fun j => ?_) rank
  · rw [vertexPart, Fin.cases_zero, newSegment_occupation]
    change (decide (col = P.ascendingColumn row.succ ⟨0, Nat.zero_lt_succ row.val⟩) = true) ↔ _
    rw [decide_eq_true_eq]
    exact eq_comm
  · rw [vertexPart, Fin.cases_succ, oldSegment_occupation (P.ascendingColumn_stagger row j).2]
    simp [eq_comm]

theorem vertexPart_south {N : ℕ} (P : PathRows N) (row col : Fin N) (rank : Fin row.succ.val) :
    (P.vertexPart row col rank).occupation.south = true ↔
      ∃ j : Fin row.val, j.succ = rank ∧ P.ascendingColumn row.castSucc j = col := by
  change Fin (row.val + 1) at rank
  refine Fin.cases ?_ (fun j => ?_) rank
  · rw [vertexPart, Fin.cases_zero, newSegment_occupation]
    simp
  · rw [vertexPart, Fin.cases_succ, oldSegment_occupation (P.ascendingColumn_stagger row j).2]
    simp [eq_comm]

end PathRows

namespace PathRows

theorem existsUnique_vertexPart_west {N : ℕ} (P : PathRows N) (row col : Fin N) :
    (P.edges.occupation row col).west = true ↔
      ∃! rank, (P.vertexPart row col rank).occupation.west = true := by
  change P.edges.horizontal row col.castSucc = true ↔ _
  simpa only [vertexPart_west] using P.horizontal_eq_true_iff_existsUnique_path row col.castSucc

theorem existsUnique_vertexPart_south {N : ℕ} (P : PathRows N) (row col : Fin N) :
    (P.edges.occupation row col).south = true ↔
      ∃! rank, (P.vertexPart row col rank).occupation.south = true := by
  change P.edges.vertical row.castSucc col = true ↔ _
  rw [P.edges_vertical_eq_true]
  constructor
  · intro hcol
    obtain ⟨j, hj⟩ := P.exists_ascendingColumn_of_mem row.castSucc hcol
    refine ⟨j.succ, (P.vertexPart_south row col j.succ).mpr ⟨j, rfl, hj⟩, ?_⟩
    intro rank hrank
    obtain ⟨i, hiRank, hi⟩ := (P.vertexPart_south row col rank).mp hrank
    have hij : i = j := ((P.occupied row.castSucc).orderEmbOfFin (P.rowCard row.castSucc)).injective
      (hi.trans hj.symm)
    exact hiRank.symm.trans (congrArg Fin.succ hij)
  · rintro ⟨rank, hrank, _⟩
    obtain ⟨j, _, hj⟩ := (P.vertexPart_south row col rank).mp hrank
    exact hj ▸ Finset.orderEmbOfFin_mem _ _ j

theorem vertexPart_north_eq_of_west {N : ℕ} (P : PathRows N) (row col : Fin N)
    (rank : Fin row.succ.val) (hwest : (P.vertexPart row col rank).occupation.west = true) :
    (P.vertexPart row col rank).occupation.north = (P.edges.occupation row col).north := by
  suffices h : (P.vertexPart row col rank).occupation.north = true ↔
      (P.edges.occupation row col).north = true by
    cases hleft : (P.vertexPart row col rank).occupation.north <;>
      cases hright : (P.edges.occupation row col).north <;> simp_all
  change (P.vertexPart row col rank).occupation.north = true ↔
    P.edges.vertical row.succ col = true
  rw [P.vertexPart_north, P.edges_vertical_eq_true]
  constructor
  · intro h
    exact h ▸ Finset.orderEmbOfFin_mem _ _ rank
  · intro hcol
    obtain ⟨j, hj⟩ := P.exists_ascendingColumn_of_mem row.succ hcol
    have hBefore := prefixCount_at_orderEmbOfFin _ (P.rowCard row.succ) j
    change prefixCount (P.occupied row.succ) (P.ascendingColumn row.succ j).castSucc =
      j.val at hBefore
    rw [hj] at hBefore
    have hw := ((P.horizontalUsed_iff_prefix row rank col.castSucc).mp
      ((P.vertexPart_west row col rank).mp hwest)).2
    have heq : j = rank := Fin.ext (hBefore.symm.trans hw)
    exact heq ▸ hj

theorem vertexPart_east_eq_of_south {N : ℕ} (P : PathRows N) (row col : Fin N)
    (rank : Fin row.succ.val) (hsouth : (P.vertexPart row col rank).occupation.south = true) :
    (P.vertexPart row col rank).occupation.east = (P.edges.occupation row col).east := by
  suffices h : (P.vertexPart row col rank).occupation.east = true ↔
      (P.edges.occupation row col).east = true by
    cases hleft : (P.vertexPart row col rank).occupation.east <;>
      cases hright : (P.edges.occupation row col).east <;> simp_all
  change (P.vertexPart row col rank).occupation.east = true ↔
    P.edges.horizontal row col.succ = true
  rw [P.vertexPart_east, P.horizontalUsed_iff_prefix, P.edges_horizontal_eq_true]
  obtain ⟨j, hjRank, hj⟩ := (P.vertexPart_south row col rank).mp hsouth
  have hbefore := prefixCount_at_orderEmbOfFin _ (P.rowCard row.castSucc) j
  change prefixCount (P.occupied row.castSucc) (P.ascendingColumn row.castSucc j).castSucc =
    j.val at hbefore
  rw [hj] at hbefore
  have hmem : col ∈ P.occupied row.castSucc := hj ▸ Finset.orderEmbOfFin_mem _ _ j
  have hafter : prefixCount (P.occupied row.castSucc) col.succ = rank.val := by
    rw [prefixCount_succ, if_pos hmem, hbefore, ← hjRank]
    rfl
  rw [hafter]
  simp

end PathRows

namespace Occupation

/-- The single-path factor of the path, if any, arriving from the west. -/
noncomputable def westFactor (o : Occupation) (W : Weights) : ℝ :=
  if o.west then if o.north then W.turnRatio else W.straightRatio else 1

/-- The single-path factor of the path, if any, arriving from the south. -/
noncomputable def southFactor (o : Occupation) (W : Weights) : ℝ :=
  if o.south then if o.east then W.turnRatio else W.straightRatio else 1

theorem normalized_weight_eq_factors (o : Occupation) (W : Weights) (h : o.Ice) :
    o.weight W / W.a = o.westFactor W * o.southFactor W *
      (if o = Vertex.full.occupation then W.contactFactor else 1) := by
  obtain ⟨v, rfl⟩ := Vertex.occupation_surjective o h
  cases v
  · simp [westFactor, southFactor, Vertex.occupation, weight, ne_of_gt W.a_pos]
  · simpa [westFactor, southFactor, Vertex.occupation, weight, ne_of_gt W.a_pos, pow_two]
      using W.normalized_contact.symm
  · simp [westFactor, southFactor, Vertex.occupation, weight, Weights.straightRatio]
  · simp [westFactor, southFactor, Vertex.occupation, weight, Weights.straightRatio]
  · simp [westFactor, southFactor, Vertex.occupation, weight, Weights.turnRatio]
  · simp [westFactor, southFactor, Vertex.occupation, weight, Weights.turnRatio]

end Occupation

namespace Vertex

theorem normalizedWeight_eq_factors (W : Weights) {v : Vertex} (h : v ≠ .full) :
    normalizedWeight W v = v.occupation.westFactor W * v.occupation.southFactor W := by
  have hocc : v.occupation ≠ Vertex.full.occupation := fun hv => h (occupation_injective hv)
  simpa only [normalizedWeight, weight, if_neg hocc, mul_one] using
    v.occupation.normalized_weight_eq_factors W v.occupation_ice

end Vertex

private theorem prod_incoming_factor {I : Type*} [Fintype I]
    (incoming outgoing : I → Bool) (incomingWhole outgoingWhole : Bool) (B C : ℝ)
    (hExist : incomingWhole = true ↔ ∃! i, incoming i = true)
    (hPresent : ∀ i, incoming i = true → incomingWhole = true)
    (hAgree : ∀ i, incoming i = true → outgoing i = outgoingWhole) :
    (∏ i, if incoming i then (if outgoing i then C else B) else 1) =
      if incomingWhole then (if outgoingWhole then C else B) else 1 := by
  classical
  by_cases hi : incomingWhole = true
  · obtain ⟨i, hin, huniq⟩ := hExist.mp hi
    rw [if_pos hi, Finset.prod_eq_single_of_mem i (Finset.mem_univ i), if_pos hin, hAgree i hin]
    intro j _ hne
    exact if_neg fun hj => hne (huniq j hj)
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro i _
    exact if_neg fun h => hi (hPresent i h)

namespace PathRows

private theorem vertexPart_west_present {N : ℕ} (P : PathRows N) (row col : Fin N)
    (rank : Fin row.succ.val) (h : (P.vertexPart row col rank).occupation.west = true) :
    (P.edges.occupation row col).west = true := by
  change P.edges.horizontal row col.castSucc = true
  apply (P.edges_horizontal_eq_true row col.castSucc).mpr
  obtain ⟨hLo, hUp⟩ := (P.horizontalUsed_iff_prefix row rank col.castSucc).mp
    ((P.vertexPart_west row col rank).mp h)
  exact hUp.trans hLo.symm

private theorem vertexPart_south_present {N : ℕ} (P : PathRows N) (row col : Fin N)
    (rank : Fin row.succ.val) (h : (P.vertexPart row col rank).occupation.south = true) :
    (P.edges.occupation row col).south = true := by
  change P.edges.vertical row.castSucc col = true
  apply (P.edges_vertical_eq_true row.castSucc col).mpr
  obtain ⟨j, _, hj⟩ := (P.vertexPart_south row col rank).mp h
  exact hj ▸ Finset.orderEmbOfFin_mem _ _ j

/-- The local product of isolated path weights acquires one contact factor
exactly at a full vertex. -/
theorem normalized_vertex_weight {N : ℕ} (P : PathRows N) (W : Weights) (row col : Fin N) :
    (P.edges.occupation row col).weight W / W.a =
      (∏ rank, Vertex.normalizedWeight W (P.vertexPart row col rank)) *
        (if P.edges.occupation row col = Vertex.full.occupation then W.contactFactor else 1) := by
  let whole := P.edges.occupation row col
  let part := fun rank => (P.vertexPart row col rank).occupation
  have hwest : (∏ rank, (part rank).westFactor W) = whole.westFactor W :=
    prod_incoming_factor (fun rank => (part rank).west) (fun rank => (part rank).north)
      whole.west whole.north W.straightRatio W.turnRatio (P.existsUnique_vertexPart_west row col)
      (P.vertexPart_west_present row col) (P.vertexPart_north_eq_of_west row col)
  have hsouth : (∏ rank, (part rank).southFactor W) = whole.southFactor W :=
    prod_incoming_factor (fun rank => (part rank).south) (fun rank => (part rank).east)
      whole.south whole.east W.straightRatio W.turnRatio (P.existsUnique_vertexPart_south row col)
      (P.vertexPart_south_present row col) (P.vertexPart_east_eq_of_south row col)
  change whole.weight W / W.a = _ * (if whole = Vertex.full.occupation then W.contactFactor else 1)
  rw [whole.normalized_weight_eq_factors W (P.edges_domainWall.ice row col),
    ← hwest, ← hsouth, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun rank _ =>
    (Vertex.normalizedWeight_eq_factors W (P.vertexPart_ne_full row col rank)).symm

/-- The full normalized weight of a row is the product of the isolated
weights of its paths, times the contact factor at every full vertex. -/
theorem normalized_row_weight {N : ℕ} (P : PathRows N) (W : Weights) (row : Fin N) :
    (∏ col, (P.edges.occupation row col).weight W / W.a) =
      (W.straightRatio ^ (P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩).val *
        W.turnRatio *
        ∏ j : Fin row.val, rowWeight W
          ((P.ascendingColumn row.succ j.succ).val - (P.ascendingColumn row.castSucc j).val)) *
      W.contactFactor ^ (Finset.univ.filter fun col =>
        P.edges.occupation row col = Vertex.full.occupation).card := by
  simp_rw [P.normalized_vertex_weight W row]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  change ((∏ rank : Fin (row.val + 1), ∏ col, Vertex.normalizedWeight W (P.vertexPart row col rank)) *
    ∏ col, if P.edges.occupation row col = Vertex.full.occupation then W.contactFactor else 1) = _
  rw [Fin.prod_univ_succ, Finset.prod_ite (fun _ : Fin N => W.contactFactor) (fun _ => (1 : ℝ)),
    Finset.prod_const, Finset.prod_const_one, mul_one]
  simp only [vertexPart, Fin.cases_zero, Fin.cases_succ, newSegment_weight]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  exact oldSegment_weight W (P.ascendingColumn_stagger row j).2

end PathRows

namespace PathRows

/-- The ranked paths that arrive from the south at a contact in this row. -/
def contactRanks {N : ℕ} (P : PathRows N) (row : Fin N) : Finset (Fin row.val) :=
  Finset.univ.filter fun j => P.pathColumn row.castSucc j = P.pathColumn row.succ j.succ

theorem fullVertex_count_eq_contactRanks {N : ℕ} (P : PathRows N) (row : Fin N) :
    (Finset.univ.filter fun col => P.edges.occupation row col = Vertex.full.occupation).card =
      (P.contactRanks row).card := by
  have hset : (P.contactRanks row).image (P.pathColumn row.castSucc) =
      Finset.univ.filter (fun col => P.edges.occupation row col = Vertex.full.occupation) := by
    ext col
    simp only [contactRanks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [P.full_iff_contact row col]
    constructor
    · rintro ⟨j, heq, hcol⟩
      exact ⟨j, hcol, heq.symm.trans hcol⟩
    · rintro ⟨j, hlo, hup⟩
      exact ⟨j, hlo.trans hup.symm, hlo⟩
  rw [← hset, Finset.card_image_of_injective _ (P.pathColumn_strictAnti row.castSucc).injective]

theorem normalized_row_weight_by_rank {N : ℕ} (P : PathRows N) (W : Weights) (row : Fin N) :
    (∏ col, (P.edges.occupation row col).weight W / W.a) =
      (W.straightRatio ^ (P.pathColumn row.succ (Fin.last row.val)).val * W.turnRatio *
        ∏ j : Fin row.val, rowWeight W
          ((P.pathColumn row.succ j.castSucc).val - (P.pathColumn row.castSucc j).val)) *
      W.contactFactor ^ (P.contactRanks row).card := by
  rw [P.normalized_row_weight W row, P.fullVertex_count_eq_contactRanks row]
  have hnew : P.ascendingColumn row.succ ⟨0, Nat.succ_pos row.val⟩ =
      P.pathColumn row.succ (Fin.last row.val) := by
    unfold pathColumn
    rw [Fin.rev_last]
    rfl
  rw [hnew]
  congr 2
  let e : Fin row.val ≃ Fin row.val := Function.Involutive.toPerm Fin.rev Fin.rev_rev
  apply Fintype.prod_equiv e
  intro j
  change _ = rowWeight W
    ((P.pathColumn row.succ j.rev.castSucc).val - (P.pathColumn row.castSucc j.rev).val)
  simp only [pathColumn, Fin.rev_castSucc, Fin.rev_rev]

end PathRows

namespace Configuration

/-- The normalized weight of a configuration row in the rank convention of
the manuscript. -/
theorem normalized_row_weight {N : ℕ} (σ : Configuration N) (W : Weights) (row : Fin N) :
    (∏ col, (σ.val.occupation row col).weight W / W.a) =
      (W.straightRatio ^ (σ.pathRows.pathColumn row.succ (Fin.last row.val)).val * W.turnRatio *
        ∏ j : Fin row.val, rowWeight W
          ((σ.pathRows.pathColumn row.succ j.castSucc).val -
            (σ.pathRows.pathColumn row.castSucc j).val)) *
      W.contactFactor ^ (σ.pathRows.contactRanks row).card := by
  have h := σ.pathRows.normalized_row_weight_by_rank W row
  have he := congrArg (fun τ : Configuration N => ∏ col,
    (τ.val.occupation row col).weight W / W.a) (pathRows_configuration σ)
  change (∏ col, (σ.pathRows.edges.occupation row col).weight W / W.a) =
    (∏ col, (σ.val.occupation row col).weight W / W.a) at he
  rw [he] at h
  exact h

end Configuration

end SixVertexJams
