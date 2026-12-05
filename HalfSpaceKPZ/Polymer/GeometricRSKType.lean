module

public import HalfSpaceKPZ.Polymer.GeometricRSKGreene

/-! # Row and column type of the geometric RSK output -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Product of the original weights in the rectangle ending at ((i,j)). -/
@[expose] def grskPrefixWeight {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) : ℝ :=
  ∏ r : Fin (i.val + 1), ∏ c : Fin (j.val + 1),
    (w (Fin.castLE (Nat.succ_le_of_lt i.isLt) r, Fin.castLE (Nat.succ_le_of_lt j.isLt) c)).val

theorem grskPrefixWeight_pos {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    0 < grskPrefixWeight w i j := by
  exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ (w _).property

/-- The maximal corner flag minor is the product of the input weights. -/
theorem grskPrefixProduct_maximal {m n : ℕ} (w : GRSKRectangle m (n + 1))
    (i : Fin m) (j : Fin (n + 1)) :
    grskPrefixProduct w (i,j) (min i.val j.val + 1) = grskPrefixWeight w i j := by
  rw [grskPrefixProduct_eq_grskFlag w i j le_rfl]
  let hi := Nat.succ_le_of_lt i.isLt
  let hj := Nat.succ_le_of_lt j.isLt
  let rows := grskRows w hi
  have hlen : rows.length = i.val + 1 := length_grskRows _ _
  let T := ∏ r : Fin rows.length, ∏ c : Fin (j.val + 1), rows[r] (Fin.castLE hj c)
  change stripFlagMinor rows (min i.val j.val + 1) (j.val + 1) = grskPrefixWeight w i j
  calc
    stripFlagMinor rows (min i.val j.val + 1) (j.val + 1) = T := by
      rcases le_or_gt i.val j.val with h | h
      · rw [min_eq_left h, ← hlen]
        exact stripFlagMinor_eq_prod_of_height rows (by omega) hj
      · rw [min_eq_right h.le]
        exact stripFlagMinor_eq_prod_of_width rows hj
    _ = grskPrefixWeight w i j := by
      unfold T grskPrefixWeight
      apply Fintype.prod_equiv (finCongr hlen)
      intro r
      apply Finset.prod_congr rfl
      intro c _
      let f (p : Fin (i.val + 1)) (q : Fin (n + 1)) := (w (Fin.castLE hi p, q)).val
      have hr : r.val < (List.ofFn f).length := r.isLt
      change ((List.ofFn f)[r.val]'hr) (Fin.castLE hj c) = _
      rw [List.getElem_ofFn hr]
      rfl

private theorem geometricRSKRectangle_eq_grskSweep {m n : ℕ} (w : GRSKRectangle m n) :
    geometricRSKRectangle m n w = grskSweep (grskRowMajor m n) w := by
  simp only [grskSweep, grskRowMajor, List.foldl_flatMap, List.foldl_map, geometricRSKRectangle_apply]

/-- A corner on the outer edge of the rectangle keeps its full diagonal in
the final gRSK array. -/
theorem grskDiagonalProduct_eq_prefix_edge {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (hp : p.1.val + 1 = m ∨ p.2.val + 1 = n)
    {k : ℕ} (hk : k ≤ min p.1.val p.2.val + 1) :
    grskDiagonalProduct (geometricRSKRectangle m n w) p.1 p.2 k = grskPrefixProduct w p k := by
  unfold grskDiagonalProduct grskPrefixProduct
  apply Finset.prod_congr rfl
  intro r hr
  have hr' : r ≤ min p.1.val p.2.val := by have h := Finset.mem_range.mp hr; omega
  rw [geometricRSKRectangle_eq_grskSweep]
  apply congrArg Subtype.val
  apply grskSweep_filter_prefix _ (pairwise_grskRowMajor m n) p _
    (grskDiagonalCell_diagonal p.1 p.2 hr')
  intro q _ hq
  change ¬ (q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val) at hq
  unfold grskDiagonal
  have hq₁ := q.1.isLt
  have hq₂ := q.2.isLt
  omega

/-- The prefix weight factors into the preceding rows and the final row. -/
theorem grskPrefixWeight_row {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskPrefixWeight w i j =
      (if i.val = 0 then 1 else grskPrefixWeight w (previousIndex i) j) *
        (∏ c : Fin (j.val + 1), (w (i, Fin.castLE (Nat.succ_le_of_lt j.isLt) c)).val) := by
  let f (r : Fin (i.val + 1)) :=
    ∏ c : Fin (j.val + 1),
      (w (Fin.castLE (Nat.succ_le_of_lt i.isLt) r, Fin.castLE (Nat.succ_le_of_lt j.isLt) c)).val
  change (∏ r, f r) = _
  rw [Fin.prod_univ_castSucc]
  have hlast : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  simp only [f, hlast]
  congr 1
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    let : IsEmpty (Fin i.val) := ⟨fun r ↦ by have h := r.isLt; omega⟩
    exact Fintype.prod_empty _
  · rw [ite_eq_right hi, grskPrefixWeight]
    have hpi : (previousIndex i).val + 1 = i.val := by
      change i.val - 1 + 1 = i.val
      omega
    apply Fintype.prod_equiv (finCongr hpi.symm)
    intro r
    rfl

private theorem grskPrefixWeight_col {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskPrefixWeight w i j =
      (if j.val = 0 then 1 else grskPrefixWeight w i (previousIndex j)) *
        (∏ r : Fin (i.val + 1), (w (Fin.castLE (Nat.succ_le_of_lt i.isLt) r, j)).val) := by
  let f (c : Fin (j.val + 1)) :=
    ∏ r : Fin (i.val + 1),
      (w (Fin.castLE (Nat.succ_le_of_lt i.isLt) r, Fin.castLE (Nat.succ_le_of_lt j.isLt) c)).val
  rw [grskPrefixWeight, Finset.prod_comm]
  change (∏ c, f c) = _
  rw [Fin.prod_univ_castSucc]
  have hlast : Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.last j.val) = j := Fin.ext rfl
  simp only [f, hlast]
  congr 1
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj]
    let : IsEmpty (Fin j.val) := ⟨fun r ↦ by have h := r.isLt; omega⟩
    exact Fintype.prod_empty _
  · rw [ite_eq_right hj, grskPrefixWeight]
    have hpj : (previousIndex j).val + 1 = j.val := by
      change j.val - 1 + 1 = j.val
      omega
    rw [Finset.prod_comm (f := fun r c ↦
      (w (Fin.castLE (Nat.succ_le_of_lt i.isLt) r,
        Fin.castLE (Nat.succ_le_of_lt (previousIndex j).isLt) c)).val)]
    apply Fintype.prod_equiv (finCongr hpj.symm)
    intro c
    rfl

/-- The row type of the geometric RSK output is the product of the weights
of the corresponding input row. -/
theorem geometricRSKRectangle_row_type {m n : ℕ} (w : GRSKRectangle m (n + 1)) (i : Fin m) :
    let T := geometricRSKRectangle m (n + 1) w
    grskDiagonalProduct T i (Fin.last n) (min i.val n + 1) /
      (if i.val = 0 then 1 else
        grskDiagonalProduct T (previousIndex i) (Fin.last n) (min (previousIndex i).val n + 1)) =
      ∏ j : Fin (n + 1), (w (i,j)).val := by
  let j := Fin.last n
  have h (r : Fin m) :
      grskDiagonalProduct (geometricRSKRectangle m (n + 1) w) r j (min r.val n + 1) =
        grskPrefixWeight w r j := by
    exact (grskDiagonalProduct_eq_prefix_edge w (r,j) (Or.inr rfl) le_rfl).trans
      (grskPrefixProduct_maximal w r j)
  change _ / (if i.val = 0 then 1 else grskDiagonalProduct (geometricRSKRectangle m (n + 1) w)
    (previousIndex i) j (min (previousIndex i).val n + 1)) = _
  rw [h i, h (previousIndex i), grskPrefixWeight_row]
  have hden : (if i.val = 0 then 1 else grskPrefixWeight w (previousIndex i) j) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · exact (grskPrefixWeight_pos _ _ _).ne'
  rw [mul_comm, mul_div_cancel_right₀ _ hden]
  rfl

/-- The column type of the geometric RSK output is the product of the
weights of the corresponding input column. -/
theorem geometricRSKRectangle_col_type {m n : ℕ} (w : GRSKRectangle (m + 1) (n + 1))
    (j : Fin (n + 1)) :
    let T := geometricRSKRectangle (m + 1) (n + 1) w
    grskDiagonalProduct T (Fin.last m) j (min m j.val + 1) /
      (if j.val = 0 then 1 else
        grskDiagonalProduct T (Fin.last m) (previousIndex j) (min m (previousIndex j).val + 1)) =
      ∏ i : Fin (m + 1), (w (i,j)).val := by
  let i := Fin.last m
  have h (c : Fin (n + 1)) :
      grskDiagonalProduct (geometricRSKRectangle (m + 1) (n + 1) w) i c (min m c.val + 1) =
        grskPrefixWeight w i c := by
    exact (grskDiagonalProduct_eq_prefix_edge w (i,c) (Or.inl rfl) le_rfl).trans
      (grskPrefixProduct_maximal w i c)
  change _ / (if j.val = 0 then 1 else grskDiagonalProduct (geometricRSKRectangle (m + 1) (n + 1) w)
    i (previousIndex j) (min m (previousIndex j).val + 1)) = _
  rw [h j, h (previousIndex j), grskPrefixWeight_col]
  have hden : (if j.val = 0 then 1 else grskPrefixWeight w i (previousIndex j)) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · exact (grskPrefixWeight_pos _ _ _).ne'
  rw [mul_comm, mul_div_cancel_right₀ _ hden]
  rfl

end HalfSpaceKPZ.Polymer
