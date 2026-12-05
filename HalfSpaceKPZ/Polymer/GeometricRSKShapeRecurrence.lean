module

public import HalfSpaceKPZ.Polymer.GeometricRSKPrefix

/-! # Corner product recurrences for geometric RSK -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

@[simp] theorem grskPrefixProduct_zero {m n : ℕ} (w : GRSKRectangle m n) (p : Fin m × Fin n) :
    grskPrefixProduct w p 0 = 1 := by
  simp [grskPrefixProduct, grskDiagonalProduct]

theorem grskPrefixProduct_succ {m n : ℕ} (w : GRSKRectangle m n) (p : Fin m × Fin n) (k : ℕ) :
    grskPrefixProduct w p (k + 1) = grskPrefixProduct w p k *
      (grskPrefix w p (grskDiagonalCell p.1 p.2 k)).val := by
  simp only [grskPrefixProduct, grskDiagonalProduct, Finset.prod_range_succ]

theorem grskPrefixProduct_one_recurrence {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskPrefixProduct w (i,j) 1 = (w (i,j)).val *
      (if i.val = 0 then
        if j.val = 0 then 1 else grskPrefixProduct w (i, previousIndex j) 1
      else if j.val = 0 then grskPrefixProduct w (previousIndex i, j) 1
      else grskPrefixProduct w (previousIndex i, j) 1 + grskPrefixProduct w (i, previousIndex j) 1) := by
  have hzero (p : Fin m × Fin n) : grskDiagonalCell p.1 p.2 0 = p := by
    apply Prod.ext <;> apply Fin.ext <;> exact Nat.sub_zero _
  have hhead (p : Fin m × Fin n) :
      grskPrefixProduct w p 1 = (grskPrefix w p p).val := by
    rw [grskPrefixProduct_succ, grskPrefixProduct_zero, hzero, one_mul]
  let u := grskBefore w (i,j)
  rw [grskPrefixProduct_after _ _ (Nat.succ_le_succ (Nat.zero_le _))]
  change grskDiagonalProduct (grskInsert i j u) i j 1 = _
  simp only [grskDiagonalProduct, Finset.prod_range_one]
  rw [show grskDiagonalCell i j 0 = (i,j) from hzero (i,j), grskInsert_se,
    show u (i,j) = w (i,j) from grskBefore_input w _]
  have hn (hi : i.val ≠ 0) :
      u (previousIndex i, j) = grskPrefix w (previousIndex i, j) (previousIndex i, j) := by
    have hlt : previousIndex i < i := show i.val - 1 < i.val by omega
    apply grskBefore_eq_prefix w (previousIndex i, j) (i,j) _ rfl (Or.inl hlt)
    · change i.val ≤ i.val - 1 + 1
      omega
    · exact Nat.le_succ _
  have hw (hj : j.val ≠ 0) :
      u (i, previousIndex j) = grskPrefix w (i, previousIndex j) (i, previousIndex j) := by
    have hlt : previousIndex j < j := show j.val - 1 < j.val by omega
    apply grskBefore_eq_prefix w (i, previousIndex j) (i,j) _ rfl (Or.inr ⟨rfl, hlt⟩)
    · exact Nat.le_succ _
    · change j.val ≤ j.val - 1 + 1
      omega
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [grskIncoming, hi, hj]
  · simp [grskIncoming, hi, hj, hw hj, hhead]
  · simp [grskIncoming, hi, hj, hn hi, hhead]
  · simp [grskIncoming, hi, hj, hn hi, hw hj, hhead]

/-- The shape recurrence agrees with the interior flag-minor recurrence.
The corner term covers the case when both predecessor diagonals end. -/
theorem grskPrefixProduct_succ_recurrence {m n : ℕ} (w : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) (hi : i.val ≠ 0) (hj : j.val ≠ 0) {k : ℕ}
    (hk : k ≤ min i.val j.val) :
    let north := (previousIndex i, j)
    let west := (i, previousIndex j)
    grskPrefixProduct w (i,j) (k + 1) * grskPrefixProduct w (previousIndex i, previousIndex j) k =
      (w (i,j)).val *
        ((if k < i.val then grskPrefixProduct w north (k + 1) * grskPrefixProduct w west k else 0) +
         (if k < j.val then grskPrefixProduct w north k * grskPrefixProduct w west (k + 1) else 0) +
         (if k = i.val ∧ k = j.val then
           grskPrefixProduct w north k * grskPrefixProduct w west k else 0)) := by
  let u := grskBefore w (i, j)
  let s := grskDiagonalCell i j k
  let north := (previousIndex i, j)
  let west := (i, previousIndex j)
  have hs₁ : s.1.val = i.val - k := rfl
  have hs₂ : s.2.val = j.val - k := rfl
  have hni :
      grskDiagonalCell north.1 north.2 k = (previousIndex s.1, s.2) := by
    apply Prod.ext
    · apply Fin.ext
      change i.val - 1 - k = i.val - k - 1
      omega
    · rfl
  have hwi :
      grskDiagonalCell west.1 west.2 k = (s.1, previousIndex s.2) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change j.val - 1 - k = j.val - k - 1
      omega
  have hn (hk' : k < i.val) :
      grskPrefixProduct w north (k + 1) =
        grskPrefixProduct w north k * (u (previousIndex s.1, s.2)).val := by
    rw [grskPrefixProduct_succ]
    congr 1
    have hdi : grskDiagonal (grskDiagonalCell north.1 north.2 k) = grskDiagonal north := by
      apply grskDiagonalCell_diagonal
      change k ≤ min (i.val - 1) j.val
      omega
    have hlt : previousIndex i < i := show i.val - 1 < i.val by omega
    have h := grskBefore_eq_prefix w north (i,j) _ hdi (Or.inl hlt)
      (by change i.val ≤ i.val - 1 + 1; omega) (Nat.le_succ _)
    rw [hni] at h ⊢
    exact congrArg Subtype.val h.symm
  have hw (hk' : k < j.val) :
      grskPrefixProduct w west (k + 1) =
        grskPrefixProduct w west k * (u (s.1, previousIndex s.2)).val := by
    rw [grskPrefixProduct_succ]
    congr 1
    have hdi : grskDiagonal (grskDiagonalCell west.1 west.2 k) = grskDiagonal west := by
      apply grskDiagonalCell_diagonal
      change k ≤ min i.val (j.val - 1)
      omega
    have hlt : previousIndex j < j := show j.val - 1 < j.val by omega
    have h := grskBefore_eq_prefix w west (i,j) _ hdi (Or.inr ⟨rfl, hlt⟩)
      (Nat.le_succ _) (by change j.val ≤ j.val - 1 + 1; omega)
    rw [hwi] at h ⊢
    exact congrArg Subtype.val h.symm
  rw [grskPrefixProduct_insert_real w i j hi hj hk]
  change (w (i,j)).val * grskIncoming u s.1 s.2 *
    (grskPrefixProduct w north k * grskPrefixProduct w west k) = (w (i,j)).val *
      ((if k < i.val then grskPrefixProduct w north (k + 1) * grskPrefixProduct w west k else 0) +
       (if k < j.val then grskPrefixProduct w north k * grskPrefixProduct w west (k + 1) else 0) +
       (if k = i.val ∧ k = j.val then grskPrefixProduct w north k * grskPrefixProduct w west k else 0))
  by_cases h₁ : k < i.val <;> by_cases h₂ : k < j.val
  · have hz₁ : s.1.val ≠ 0 := by omega
    have hz₂ : s.2.val ≠ 0 := by omega
    have he : ¬ (k = i.val ∧ k = j.val) := by omega
    simp only [grskIncoming, hz₁, hz₂, h₁, h₂, ite_true, ite_false, hn h₁, hw h₂, he, add_zero]
    ring
  · have hz₁ : s.1.val ≠ 0 := by omega
    have hz₂ : s.2.val = 0 := by omega
    have he : ¬ (k = i.val ∧ k = j.val) := by omega
    simp only [grskIncoming, hz₁, hz₂, h₁, h₂, ite_true, ite_false, hn h₁, he, add_zero]
    ring
  · have hz₁ : s.1.val = 0 := by omega
    have hz₂ : s.2.val ≠ 0 := by omega
    have he : ¬ (k = i.val ∧ k = j.val) := by omega
    simp only [grskIncoming, hz₁, hz₂, h₁, h₂, ite_true, ite_false, hw h₂, he, zero_add, add_zero]
    ring
  · have hz₁ : s.1.val = 0 := by omega
    have hz₂ : s.2.val = 0 := by omega
    have he : k = i.val ∧ k = j.val := by omega
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left he]
    simp only [grskIncoming, hz₁, hz₂, ite_true, zero_add, mul_one]

end HalfSpaceKPZ.Polymer
