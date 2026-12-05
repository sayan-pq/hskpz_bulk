module

public import HalfSpaceKPZ.Polymer.GeometricRSK
public import HalfSpaceKPZ.Polymer.GeometricRSKShapeAlgebra
import Init.Data.List.Nat.Range

/-! # The diagonal affected by a geometric RSK insertion -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The cell at offset (k) northwest of ((i,j)). For an insertion this
is used up to the first boundary cell, at offset (min(i,j)). -/
@[expose] def grskDiagonalCell {m n : ℕ} (i : Fin m) (j : Fin n) (k : ℕ) : Fin m × Fin n :=
  (⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩, ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)

private theorem grskDiagonalCell_zero {m n : ℕ} (i : Fin m) (j : Fin n) :
    grskDiagonalCell i j 0 = (i, j) :=
  Prod.ext (Fin.ext (Nat.sub_zero _)) (Fin.ext (Nat.sub_zero _))

private theorem grskDiagonalCell_next {m n : ℕ} (i : Fin m) (j : Fin n) (k : ℕ) :
    (previousIndex (grskDiagonalCell i j k).1, previousIndex (grskDiagonalCell i j k).2) =
      grskDiagonalCell i j (k + 1) := by
  apply Prod.ext <;> apply Fin.ext <;> exact Nat.sub_sub ..

theorem grskDiagonalCell_diagonal {m n : ℕ} (i : Fin m) (j : Fin n) {k : ℕ}
    (h : k ≤ min i.val j.val) : grskDiagonal (grskDiagonalCell i j k) = grskDiagonal (i, j) := by
  rw [le_min_iff] at h
  simp only [grskDiagonal, grskDiagonalCell, Int.ofNat_sub h.1, Int.ofNat_sub h.2]
  omega

private theorem grskDiagonalCell_ne {m n : ℕ} (i : Fin m) (j : Fin n) {k r : ℕ}
    (h : k ≤ i.val) (hr : min k r < i.val) (hne : r ≠ k) :
    grskDiagonalCell i j k ≠ grskDiagonalCell i j r := by
  intro he
  have h₁ := congrArg (fun p : Fin m × Fin n ↦ p.1.val) he
  change i.val - k = i.val - r at h₁
  omega

private noncomputable def grskDiagonalStep {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) (r : ℕ) : GRSKRectangle m n :=
  grskLocalMove (grskDiagonalCell i j r).1 (grskDiagonalCell i j r).2 w

private noncomputable def grskDiagonalStage {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) (k : ℕ) : GRSKRectangle m n :=
  (List.range k).foldl (grskDiagonalStep i j) w

private theorem grskDiagonalStage_succ {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) (k : ℕ) :
    grskDiagonalStage i j w (k + 1) = grskDiagonalStep i j (grskDiagonalStage i j w k) k := by
  simp [grskDiagonalStage, List.range_succ, List.foldl_append]

private theorem grskInsert_eq_diagonalStage {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) :
    grskInsert i j w = grskDiagonalStage i j w (min i.val j.val + 1) := by
  unfold grskInsert grskDiagonalStage
  generalize List.range (min i.val j.val + 1) = L
  have hl (T : GRSKRectangle m n ≃ GRSKRectangle m n) :
      (L.foldl (fun A k ↦ A.trans (grskLocalMove
        (grskDiagonalCell i j k).1 (grskDiagonalCell i j k).2)) T) w =
        L.foldl (grskDiagonalStep i j) (T w) := by
    induction L generalizing T with
    | nil => rfl
    | cons r L ih => exact ih _
  exact hl (Equiv.refl _)

private theorem grskDiagonalFold_unchanged {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) (L : List ℕ) (p : Fin m × Fin n)
    (h : ∀ r ∈ L, p ≠ grskDiagonalCell i j r ∧ p ≠ grskDiagonalCell i j (r + 1)) :
    (L.foldl (grskDiagonalStep i j) w) p = w p := by
  induction L generalizing w with
  | nil => rfl
  | cons r L ih =>
    rw [List.foldl_cons, ih _ (fun s hs ↦ h s (List.mem_cons_of_mem r hs))]
    have hr := h r (List.mem_cons_self ..)
    apply grskLocalMove_of_ne _ _ _ _ hr.1
    change p ≠ (previousIndex (grskDiagonalCell i j r).1, previousIndex (grskDiagonalCell i j r).2)
    rw [grskDiagonalCell_next i j r]
    exact hr.2

private theorem grskDiagonalStage_off_diagonal {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) {k : ℕ} (hk : k ≤ min i.val j.val + 1)
    (p : Fin m × Fin n) (hp : grskDiagonal p ≠ grskDiagonal (i, j)) :
    grskDiagonalStage i j w k p = w p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grskDiagonalStage_succ, grskDiagonalStep,
      grskLocalMove_off_diagonal _ _ _ _]
    · exact ih (by omega)
    · rwa [grskDiagonalCell_diagonal i j (by omega)]

private theorem grskDiagonalStage_incoming {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) {k r : ℕ} (hk : k ≤ min i.val j.val + 1)
    (hr : r ≤ min i.val j.val) :
    grskIncoming (grskDiagonalStage i j w k) (grskDiagonalCell i j r).1 (grskDiagonalCell i j r).2 =
      grskIncoming w (grskDiagonalCell i j r).1 (grskDiagonalCell i j r).2 := by
  let p := grskDiagonalCell i j r
  have hdp : grskDiagonal p = grskDiagonal (i, j) := grskDiagonalCell_diagonal i j hr
  change grskIncoming _ p.1 p.2 = grskIncoming _ p.1 p.2
  have hu (h : p.1.val ≠ 0) :
      grskDiagonal (previousIndex p.1, p.2) ≠ grskDiagonal (i, j) := by
    rw [← hdp]
    simp only [grskDiagonal, previousIndex, Int.ofNat_sub (by omega : 1 ≤ p.1.val)]
    omega
  have hl (h : p.2.val ≠ 0) :
      grskDiagonal (p.1, previousIndex p.2) ≠ grskDiagonal (i, j) := by
    rw [← hdp]
    simp only [grskDiagonal, previousIndex, Int.ofNat_sub (by omega : 1 ≤ p.2.val)]
    omega
  by_cases hi : p.1.val = 0 <;> by_cases hj : p.2.val = 0
  · simp [grskIncoming, hi, hj]
  · simp [grskIncoming, hi, hj, grskDiagonalStage_off_diagonal i j w hk _ (hl hj)]
  · simp [grskIncoming, hi, hj, grskDiagonalStage_off_diagonal i j w hk _ (hu hi)]
  · simp [grskIncoming, hi, hj, grskDiagonalStage_off_diagonal i j w hk _ (hu hi),
      grskDiagonalStage_off_diagonal i j w hk _ (hl hj)]

private theorem grskDiagonalStage_cell_before {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) {k : ℕ} (hk : k ≤ min i.val j.val) :
    grskDiagonalStage i j w (k - 1) (grskDiagonalCell i j k) = w (grskDiagonalCell i j k) := by
  apply grskDiagonalFold_unchanged
  intro r hr
  have hr' := List.mem_range.mp hr
  have hi := (le_min_iff.mp hk).1
  constructor <;> apply grskDiagonalCell_ne <;> omega

private theorem grskDiagonalStage_cell_after {m n : ℕ} (i : Fin m) (j : Fin n)
    (w : GRSKRectangle m n) {k : ℕ} (hk : k ≤ min i.val j.val) :
    grskInsert i j w (grskDiagonalCell i j k) =
      grskDiagonalStage i j w (k + 1) (grskDiagonalCell i j k) := by
  have hh : min i.val j.val + 1 = (k + 1) + (min i.val j.val - k) := by omega
  rw [grskInsert_eq_diagonalStage, hh, grskDiagonalStage, List.range_add, List.foldl_append]
  apply grskDiagonalFold_unchanged
  intro r hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  have hv' := List.mem_range.mp hv
  have hi := (le_min_iff.mp hk).1
  have hm : min i.val j.val ≤ i.val := min_le_left _ _
  constructor <;> apply grskDiagonalCell_ne <;> omega

/-- The newly inserted entry is multiplied by its incoming sum. -/
theorem grskInsert_se {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    (grskInsert i j w (i,j)).val = (w (i,j)).val * grskIncoming w i j := by
  have h := grskDiagonalStage_cell_after i j w (k := 0) (Nat.zero_le _)
  rw [grskDiagonalCell_zero, grskDiagonalStage_succ] at h
  rw [h]
  have h₀ : grskDiagonalStage i j w 0 = w := rfl
  simp only [h₀, grskDiagonalStep, grskDiagonalCell_zero]
  exact grskLocalMove_se _ _ _

/-- An existing diagonal entry is first inverted by the square immediately
southeast of it, then multiplied by its own incoming sum. -/
theorem grskInsert_existing_diagonal {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    {r : ℕ} (hr : r + 1 ≤ min i.val j.val) :
    let p := grskDiagonalCell i j r
    let a := grskDiagonalCell i j (r + 1)
    (grskInsert i j w a).val =
      (w (previousIndex p.1, p.2)).val * (w (p.1, previousIndex p.2)).val *
        grskIncoming w a.1 a.2 / ((w a).val * grskIncoming w p.1 p.2) := by
  dsimp only
  let p := grskDiagonalCell i j r
  let a := grskDiagonalCell i j (r + 1)
  have ha : (previousIndex p.1, previousIndex p.2) = a := grskDiagonalCell_next i j r
  have hp₁ : p.1.val ≠ 0 := by
    change i.val - r ≠ 0
    exact Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (Nat.lt_succ_self r) ((le_min_iff.mp hr).1))
  have hp₂ : p.2.val ≠ 0 := by
    change j.val - r ≠ 0
    exact Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (Nat.lt_succ_self r) ((le_min_iff.mp hr).2))
  have hp : r ≤ min i.val j.val := by omega
  have hdp : grskDiagonal p = grskDiagonal (i, j) := grskDiagonalCell_diagonal i j hp
  have hu : grskDiagonal (previousIndex p.1, p.2) ≠ grskDiagonal (i, j) := by
    rw [← hdp]
    simp only [grskDiagonal, previousIndex, Int.ofNat_sub (by omega : 1 ≤ p.1.val)]
    omega
  have hl : grskDiagonal (p.1, previousIndex p.2) ≠ grskDiagonal (i, j) := by
    rw [← hdp]
    simp only [grskDiagonal, previousIndex, Int.ofNat_sub (by omega : 1 ≤ p.2.val)]
    omega
  change (grskInsert i j w a).val = _
  rw [grskDiagonalStage_cell_after i j w hr, grskDiagonalStage_succ]
  change (grskLocalMove a.1 a.2 (grskDiagonalStage i j w (r + 1)) a).val = _
  rw [grskLocalMove_se, grskDiagonalStage_incoming i j w (by omega) hr,
    grskDiagonalStage_succ]
  change (grskLocalMove p.1 p.2 (grskDiagonalStage i j w r) a).val *
    grskIncoming w a.1 a.2 = _
  have hn := grskLocalMove_nw (grskDiagonalStage i j w r) p.1 p.2 hp₁ hp₂
  rw [ha, grskDiagonalStage_off_diagonal i j w (by omega) _ hu,
    grskDiagonalStage_off_diagonal i j w (by omega) _ hl] at hn
  rw [grskDiagonalStage_incoming i j w (by omega) hp] at hn
  have hbefore := grskDiagonalStage_cell_before i j w hr
  change grskDiagonalStage i j w r a = w a at hbefore
  rw [hbefore] at hn
  rw [hn, div_mul_eq_mul_div]

/-- Product of the first (k) entries northwest along the diagonal through
((i,j)), including the entry at ((i,j)). -/
@[expose] def grskDiagonalProduct {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k, (w (grskDiagonalCell i j r)).val

/-- Multiplying the entries after insertion cancels each intermediate
incoming sum. This holds also when the last cell is on an edge. -/
theorem grskDiagonalProduct_insert {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    {k : ℕ} (hk : k ≤ min i.val j.val) :
    let p := grskDiagonalCell i j k
    grskDiagonalProduct (grskInsert i j w) i j (k + 1) =
      (w (i,j)).val * grskIncoming w p.1 p.2 *
        ∏ r ∈ Finset.range k, (let q := grskDiagonalCell i j r
          (w (previousIndex q.1, q.2)).val * (w (q.1, previousIndex q.2)).val /
            (w (grskDiagonalCell i j (r + 1))).val) := by
  let Q (r : ℕ) := grskDiagonalCell i j r
  let S (r : ℕ) := grskIncoming w (Q r).1 (Q r).2
  let U (r : ℕ) := (w (previousIndex (Q r).1, (Q r).2)).val *
    (w ((Q r).1, previousIndex (Q r).2)).val / (w (Q (r + 1))).val
  change grskDiagonalProduct (grskInsert i j w) i j (k + 1) =
    (w (i,j)).val * S k * ∏ r ∈ Finset.range k, U r
  rw [grskDiagonalProduct, Finset.prod_range_succ', grskDiagonalCell_zero,
    grskInsert_se, mul_comm]
  change (w (i,j)).val * S 0 *
    (∏ r ∈ Finset.range k, (grskInsert i j w (Q (r + 1))).val) = _
  have he (r : ℕ) (hr : r ∈ Finset.range k) :
      (grskInsert i j w (Q (r + 1))).val = U r * S (r + 1) / S r := by
    have hr' := Finset.mem_range.mp hr
    rw [grskInsert_existing_diagonal w i j (by omega : r + 1 ≤ min i.val j.val)]
    unfold U S Q
    field_simp [(w (grskDiagonalCell i j (r + 1))).property.ne',
      (grskIncoming_pos w (grskDiagonalCell i j r).1 (grskDiagonalCell i j r).2).ne']
  rw [Finset.prod_congr rfl he, mul_assoc, prod_diagonal_update S U
    (fun r ↦ (grskIncoming_pos w (Q r).1 (Q r).2).ne'), ← mul_assoc]

end HalfSpaceKPZ.Polymer
