module

public import HalfSpaceKPZ.Polymer.GeometricRSKShapeRecurrence
public import HalfSpaceKPZ.Polymer.GeometricRSKFlagBoundary

/-! # Corner shapes and up-right path partition functions -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The initial rows of a positive rectangle, read in their natural order. -/
@[expose] def grskRows {m n : ℕ} (w : GRSKRectangle m n) {h : ℕ} (hh : h ≤ m) :
    List (Fin n → ℝ) :=
  List.ofFn (fun (r : Fin h) (c : Fin n) ↦ (w (Fin.castLE hh r, c)).val)

@[simp] theorem length_grskRows {m n h : ℕ} (w : GRSKRectangle m n) (hh : h ≤ m) :
    (grskRows w hh).length = h := List.length_ofFn

theorem grskRows_pos {m n h : ℕ} (w : GRSKRectangle m n) (hh : h ≤ m)
    (r : Fin (grskRows w hh).length) (c : Fin n) : 0 < (grskRows w hh)[r.val] c := by
  let f (r : Fin h) (c : Fin n) := (w (Fin.castLE hh r,c)).val
  have hr : r.val < (List.ofFn f).length := r.isLt
  change 0 < ((List.ofFn f)[r.val]'hr) c
  rw [List.getElem_ofFn hr]
  exact (w _).property

theorem grskRows_succ {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) :
    grskRows w (Nat.succ_le_of_lt i.isLt) =
      grskRows w (Nat.le_of_lt i.isLt) ++ [fun c ↦ (w (i,c)).val] := by
  rw [grskRows, List.ofFn_succ_last, grskRows]
  rfl

private theorem grskRows_congr {m n h h' : ℕ} (w : GRSKRectangle m n)
    (hh : h ≤ m) (hh' : h' ≤ m) (he : h = h') : grskRows w hh = grskRows w hh' := by
  cases he
  rfl

private theorem stripFlagMinor_of_narrow {n k j : ℕ} (rows : List (Fin n → ℝ)) (h : j < k) :
    stripFlagMinor rows k j = 0 := by
  rw [stripFlagMinor, dite_eq_right (fun h' ↦ (not_le_of_gt h) h'.1)]

private theorem stripFlagMinor_one_nil {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
    stripFlagMinor ([] : List (Fin (n + 1) → ℝ)) 1 j = if j = 1 then 1 else 0 := by
  rw [stripFlagMinor_one _ hj hjn]
  change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 ⟨j - 1, by omega⟩ = _
  rw [Matrix.one_apply]
  have hEq : (0 : Fin (n + 1)) = ⟨j - 1, by omega⟩ ↔ j = 1 := by
    rw [Fin.ext_iff]
    change 0 = j - 1 ↔ j = 1
    omega
  simp only [hEq]

theorem grskPrefixProduct_one_eq_stripFlagMinor {m n : ℕ} (w : GRSKRectangle m (n + 1))
    (i : Fin m) (j : Fin (n + 1)) :
    grskPrefixProduct w (i,j) 1 =
      stripFlagMinor (grskRows w (Nat.succ_le_of_lt i.isLt)) 1 (j.val + 1) := by
  generalize hv : i.val + j.val = v
  induction v using Nat.strong_induction_on generalizing i j with
  | ind v ih =>
    rw [grskPrefixProduct_one_recurrence, grskRows_succ,
      stripFlagMinor_one_append_recurrence _ _ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt j.isLt)]
    have hN (hi : i.val ≠ 0) :
        stripFlagMinor (grskRows w (Nat.le_of_lt i.isLt)) 1 (j.val + 1) =
          grskPrefixProduct w (previousIndex i,j) 1 := by
      have hpi : (previousIndex i).val + 1 = i.val := by
        change i.val - 1 + 1 = i.val
        omega
      have hlt : (previousIndex i).val + j.val < v := by omega
      have h := ih _ hlt (previousIndex i) j rfl
      rw [grskRows_congr w _ _ hpi] at h
      exact h.symm
    have hW (hj : j.val ≠ 0) :
        stripFlagMinor (grskRows w (Nat.le_of_lt i.isLt) ++ [fun c ↦ (w (i,c)).val]) 1
          (j.val + 1 - 1) = grskPrefixProduct w (i,previousIndex j) 1 := by
      have hpj : (previousIndex j).val + 1 = j.val := by
        change j.val - 1 + 1 = j.val
        omega
      have hlt : i.val + (previousIndex j).val < v := by omega
      have h := ih _ hlt i (previousIndex j) rfl
      rw [hpj, grskRows_succ] at h
      exact h.symm
    have hleft (hj : j.val = 0) :
        stripFlagMinor (grskRows w (Nat.le_of_lt i.isLt) ++ [fun c ↦ (w (i,c)).val]) 1
          (j.val + 1 - 1) = 0 := stripFlagMinor_of_narrow _ (by omega)
    have htop (hi : i.val = 0) :
        stripFlagMinor (grskRows w (Nat.le_of_lt i.isLt)) 1 (j.val + 1) = if j.val = 0 then 1 else 0 := by
      have hnil : grskRows w (Nat.le_of_lt i.isLt) = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [length_grskRows, hi]
      rw [hnil, stripFlagMinor_one_nil (by omega) (Nat.succ_le_of_lt j.isLt)]
      simp
    change (w (i,j)).val * _ = (w (i,j)).val * _
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · rw [htop hi, hleft hj]
      simp [hi, hj]
    · rw [htop hi, hW hj]
      simp [hi, hj]
    · rw [hN hi, hleft hj]
      simp [hi, hj]
    · rw [hN hi, hW hj]
      simp [hi, hj]

/-- The transfer minor with endpoints at the corner of the specified prefix. -/
@[expose] def grskFlag {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (k : ℕ) : ℝ :=
  stripFlagMinor (grskRows w (Nat.succ_le_of_lt p.1.isLt)) k (p.2.val + 1)

private theorem grskFlag_succ_recurrence {m n : ℕ} (w : GRSKRectangle m (n + 1))
    (i : Fin m) (j : Fin (n + 1)) (_hi : i.val ≠ 0) (_hj : j.val ≠ 0)
    {k : ℕ} (hk : k ≤ min i.val j.val) (hk₀ : 0 < k) :
    let north := (previousIndex i, j)
    let west := (i, previousIndex j)
    grskFlag w (i,j) (k + 1) * grskFlag w (previousIndex i, previousIndex j) k =
      (w (i,j)).val * (grskFlag w north (k + 1) * grskFlag w west k +
        grskFlag w west (k + 1) * grskFlag w north k) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have hpi : (previousIndex i).val + 1 = i.val := by
    change i.val - 1 + 1 = i.val
    omega
  have hpj : (previousIndex j).val + 1 = j.val := by
    change j.val - 1 + 1 = j.val
    omega
  have h := stripFlagMinor_append_recurrence (q := q) (j := j.val + 1)
    (grskRows w (Nat.le_of_lt i.isLt)) (fun c ↦ (w (i,c)).val)
    (fun c ↦ (w (i,c)).property.ne') (by omega) (Nat.succ_le_of_lt j.isLt)
  have he : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (Nat.add_sub_cancel ..)
  rw [he, Nat.add_sub_cancel] at h
  rw [← grskRows_succ] at h
  simp only [grskFlag, hpj, show q + 1 + 1 = q + 2 from rfl]
  rw [grskRows_congr w _ _ hpi]
  exact h

private theorem grskPrefixProduct_eq_flag_succ {m n : ℕ} (w : GRSKRectangle m (n + 1))
    (i : Fin m) (j : Fin (n + 1)) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    {k : ℕ} (hk : k ≤ min i.val j.val) (hk₀ : 0 < k)
    (holdNW : grskPrefixProduct w (previousIndex i, previousIndex j) k =
      grskFlag w (previousIndex i, previousIndex j) k)
    (holdN : grskPrefixProduct w (previousIndex i, j) k = grskFlag w (previousIndex i, j) k)
    (holdW : grskPrefixProduct w (i, previousIndex j) k = grskFlag w (i, previousIndex j) k)
    (hN : k < i.val → grskPrefixProduct w (previousIndex i, j) (k + 1) =
      grskFlag w (previousIndex i, j) (k + 1))
    (hW : k < j.val → grskPrefixProduct w (i, previousIndex j) (k + 1) =
      grskFlag w (i, previousIndex j) (k + 1))
    (hNzero : k = i.val → k < j.val → grskFlag w (previousIndex i, j) (k + 1) = 0)
    (hNcorner : k = i.val → k = j.val →
       grskFlag w (previousIndex i, j) (k + 1) = grskFlag w (previousIndex i, j) k) :
    grskPrefixProduct w (i,j) (k + 1) = grskFlag w (i,j) (k + 1) := by
  let north := (previousIndex i, j)
  let west := (i, previousIndex j)
  have hwest₀ (he : k = j.val) : grskFlag w west (k + 1) = 0 := by
    apply stripFlagMinor_of_narrow
    change j.val - 1 + 1 < k + 1
    omega
  have hn : grskFlag w north (k + 1) * grskFlag w west k =
      (if k < i.val then grskPrefixProduct w north (k + 1) * grskPrefixProduct w west k else 0) +
      (if k = i.val ∧ k = j.val then grskPrefixProduct w north k * grskPrefixProduct w west k else 0) := by
    by_cases h₁ : k < i.val
    · have he : ¬ (k = i.val ∧ k = j.val) := by omega
      rw [ite_eq_left h₁, ite_eq_right he, ← hN h₁, ← holdW, add_zero]
    · have he₁ : k = i.val := by omega
      rw [ite_eq_right h₁, zero_add]
      by_cases h₂ : k < j.val
      · have he : ¬ (k = i.val ∧ k = j.val) := by omega
        rw [ite_eq_right he, hNzero he₁ h₂, zero_mul]
      · have he₂ : k = j.val := by omega
        rw [ite_eq_left ⟨he₁, he₂⟩, hNcorner he₁ he₂, ← holdN, ← holdW]
  have hw : grskFlag w west (k + 1) * grskFlag w north k =
      (if k < j.val then grskPrefixProduct w north k * grskPrefixProduct w west (k + 1) else 0) := by
    by_cases h₂ : k < j.val
    · rw [ite_eq_left h₂, ← hW h₂, ← holdN, mul_comm]
    · rw [ite_eq_right h₂, hwest₀ (by omega), zero_mul]
  apply mul_right_cancel₀ (grskPrefixProduct_pos w (previousIndex i, previousIndex j) k).ne'
  have hflag := grskFlag_succ_recurrence w i j hi hj hk hk₀
  change grskFlag w (i,j) (k + 1) * grskFlag w (previousIndex i, previousIndex j) k =
    (w (i,j)).val * (grskFlag w north (k + 1) * grskFlag w west k +
      grskFlag w west (k + 1) * grskFlag w north k) at hflag
  rw [← holdNW, hn, hw] at hflag
  rw [grskPrefixProduct_succ_recurrence w i j hi hj hk, hflag]
  ring

/-- Greene's identity on each rectangular prefix. -/
theorem grskPrefixProduct_eq_grskFlag {m n : ℕ} (w : GRSKRectangle m (n + 1))
    (i : Fin m) (j : Fin (n + 1)) {k : ℕ} (hk : k ≤ min i.val j.val + 1) :
    grskPrefixProduct w (i,j) k = grskFlag w (i,j) k := by
  generalize hv : i.val + j.val = v
  induction v using Nat.strong_induction_on generalizing i j k with
  | ind v ih =>
    cases k with
    | zero =>
      rw [grskPrefixProduct_zero, grskFlag, stripFlagMinor_zero _ (Nat.succ_le_of_lt j.isLt)]
    | succ k =>
      by_cases hk₀ : k = 0
      · subst k
        exact grskPrefixProduct_one_eq_stripFlagMinor w i j
      have hk' : k ≤ min i.val j.val := by omega
      have hi : i.val ≠ 0 := by omega
      have hj : j.val ≠ 0 := by omega
      have hpi : (previousIndex i).val + 1 = i.val := by
        change i.val - 1 + 1 = i.val
        omega
      have hpj : (previousIndex j).val + 1 = j.val := by
        change j.val - 1 + 1 = j.val
        omega
      have hn (r : ℕ) (hr : r ≤ min (previousIndex i).val j.val + 1) :
          grskPrefixProduct w (previousIndex i, j) r = grskFlag w (previousIndex i, j) r :=
        ih _ (by omega) (previousIndex i) j hr rfl
      have hw (r : ℕ) (hr : r ≤ min i.val (previousIndex j).val + 1) :
          grskPrefixProduct w (i, previousIndex j) r = grskFlag w (i, previousIndex j) r :=
        ih _ (by omega) i (previousIndex j) hr rfl
      have hnw : grskPrefixProduct w (previousIndex i, previousIndex j) k =
          grskFlag w (previousIndex i, previousIndex j) k :=
        ih _ (by omega) (previousIndex i) (previousIndex j) (by omega) rfl
      apply grskPrefixProduct_eq_flag_succ w i j hi hj hk' (by omega) hnw
        (hn k (by omega)) (hw k (by omega))
      · exact fun h ↦ hn (k + 1) (by omega)
      · exact fun h ↦ hw (k + 1) (by omega)
      · intro he₁ he₂
        unfold grskFlag
        apply stripFlagMinor_eq_zero_of_height_lt
        · simp only [length_grskRows]
          change (previousIndex i).val + 1 < k + 1
          omega
        · exact Nat.succ_lt_succ he₂
        · exact Nat.succ_le_of_lt j.isLt
      · intro he₁ he₂
        let rows := grskRows w (Nat.succ_le_of_lt (previousIndex i).isLt)
        have hlen : rows.length = k := (length_grskRows _ _).trans (hpi.trans he₁.symm)
        let hjn := Nat.succ_le_of_lt j.isLt
        change stripFlagMinor rows (k + 1) (j.val + 1) = stripFlagMinor rows k (j.val + 1)
        calc
          stripFlagMinor rows (k + 1) (j.val + 1) =
            ∏ r : Fin rows.length, ∏ c : Fin (j.val + 1), rows[r] (Fin.castLE hjn c) := by
              rw [he₂]
              exact stripFlagMinor_eq_prod_of_width rows hjn
          _ = stripFlagMinor rows k (j.val + 1) := by
            rw [← hlen]
            exact (stripFlagMinor_eq_prod_of_height rows (by omega) hjn).symm

theorem grskPrefix_last {m n : ℕ} (w : GRSKRectangle (m + 1) (n + 1)) :
    grskPrefix w (Fin.last m, Fin.last n) = geometricRSKRectangle (m + 1) (n + 1) w := by
  unfold grskPrefix
  rw [List.filter_eq_self.mpr (fun q _ ↦ decide_eq_true ⟨Fin.le_last _, Fin.le_last _⟩)]
  simp only [grskSweep, grskRowMajor, List.foldl_flatMap, List.foldl_map, geometricRSKRectangle_apply]

/-- Greene's identity for the actual rectangular correspondence, with
all vertex weights included in the nonintersecting path sum. -/
theorem grskDiagonalProduct_eq_disjoint_paths {m n k : ℕ}
    (w : GRSKRectangle (m + 1) (n + 1)) (hk : k ≤ min (m + 1) (n + 1)) :
    let rows := grskRows w (le_refl (m + 1))
    let h : k ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨(le_min_iff.mp hk).2, le_rfl⟩
    grskDiagonalProduct (geometricRSKRectangle (m + 1) (n + 1) w) (Fin.last m) (Fin.last n) k =
      ∑ P ∈ (Finset.univ : Finset (Fin k → StripPath (n + 1) rows.length)).filter stripPathFamilyDisjoint,
        if stripFlagEndpoints h P then ∏ i, stripPathWeight rows (P i) else 0 := by
  rw [← grskPrefix_last w]
  change grskPrefixProduct w (Fin.last m, Fin.last n) k = _
  rw [grskPrefixProduct_eq_grskFlag w (Fin.last m) (Fin.last n) (by
    change k ≤ min m n + 1
    omega)]
  exact stripFlagMinor_eq_sum_disjoint _ _

end HalfSpaceKPZ.Polymer
