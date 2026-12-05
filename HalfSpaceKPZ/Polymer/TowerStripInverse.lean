module

public import HalfSpaceKPZ.Polymer.PolymerStripTransfer

/-! # The inverse of a transfer through a short strip -/

noncomputable section

public section

open Finset Matrix

namespace HalfSpaceKPZ.Polymer

/-- The inverse of one row transfer has reciprocal diagonal entries and
minus one on the first superdiagonal. -/
@[expose] def stripRowInverse {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (if i = j then (w j)⁻¹ else 0) - (if i.val+1 = j.val then 1 else 0)

private theorem mul_stripRowInverse_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (w : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (A * stripRowInverse w) i 0 = A i 0 * (w 0)⁻¹ := by
  rw [Matrix.mul_apply]
  simp [stripRowInverse, mul_ite]

private theorem mul_stripRowInverse_succ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (w : Fin (n+1) → ℝ) (i : Fin (n+1)) (j : Fin n) :
    (A * stripRowInverse w) i j.succ = A i j.succ * (w j.succ)⁻¹ - A i j.castSucc := by
  rw [Matrix.mul_apply]
  have h (c : Fin (n+1)) : c.val+1 = j.succ.val ↔ c = j.castSucc := by
    simp only [Fin.val_succ, Fin.ext_iff, Fin.val_castSucc]
    omega
  simp only [stripRowInverse, h, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true]

theorem stripRowTransfer_mul_stripRowInverse {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, w i ≠ 0) : stripRowTransfer w * stripRowInverse w = 1 := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i j
    refine Fin.cases ?_ (fun c ↦ ?_) j
    · rw [mul_stripRowInverse_zero, stripRowTransfer_column_zero, Matrix.one_apply]
      split_ifs with h
      · exact mul_inv_cancel₀ (hw 0)
      · simp
    · rw [mul_stripRowInverse_succ, stripRowTransfer_column_succ, Matrix.one_apply,
        mul_comm (w c.succ), mul_assoc, mul_inv_cancel₀ (hw c.succ), mul_one, add_sub_cancel_right]

/-- Transfer inverse formed with the opposite product order. -/
@[expose] def stripInverse {n : ℕ} (rows : List (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  (rows.reverse.map stripRowInverse).prod

theorem stripInverse_cons {n : ℕ} (w : Fin n → ℝ) (rows : List (Fin n → ℝ)) :
    stripInverse (w :: rows) = stripInverse rows * stripRowInverse w := by
  simp [stripInverse, List.reverse_cons, List.map_append, List.prod_append]

theorem stripTransfer_mul_stripInverse {n : ℕ} (rows : List (Fin n → ℝ))
    (hw : ∀ w ∈ rows, ∀ i, w i ≠ 0) : stripTransfer rows * stripInverse rows = 1 := by
  induction rows with
  | nil => simp [stripTransfer,stripInverse]
  | cons w rows ih =>
    rw [stripInverse_cons]
    change (stripRowTransfer w * stripTransfer rows) * (stripInverse rows * stripRowInverse w) = 1
    rw [mul_assoc, ← mul_assoc (stripTransfer rows), ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)),
      one_mul, stripRowTransfer_mul_stripRowInverse w (hw w List.mem_cons_self)]

theorem stripInverse_apply_eq_zero_of_lt {n : ℕ} (rows : List (Fin n → ℝ)) (i j : Fin n)
    (h : j < i) : stripInverse rows i j = 0 := by
  induction rows generalizing j with
  | nil => simp [stripInverse, ne_of_gt h]
  | cons w rows ih =>
    rw [stripInverse_cons]
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    have hO : c.val+1 = j.val → c < i := by intro hc; exact Fin.lt_def.mpr (by omega)
    unfold stripRowInverse
    split_ifs with hEq hSucc hSucc
    · subst c
      rw [ih _ h, zero_mul]
    · subst c
      rw [ih _ h, zero_mul]
    · rw [ih _ (hO hSucc), zero_mul]
    · simp

/-- An inverse through `r` rows has bandwidth at most `r`. -/
theorem stripInverse_apply_eq_zero_of_width {n : ℕ} (rows : List (Fin n → ℝ)) (i j : Fin n)
    (h : i.val + rows.length < j.val) : stripInverse rows i j = 0 := by
  induction rows generalizing j with
  | nil =>
    have hin : i ≠ j := fun he ↦ by subst j; simp at h
    simp [stripInverse, hin]
  | cons w rows ih =>
    rw [stripInverse_cons, Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    have hO : c.val+1 = j.val → i.val+rows.length < c.val := by
      intro hc
      simp only [List.length_cons] at h
      omega
    unfold stripRowInverse
    split_ifs with hEq hSucc hSucc
    · subst c
      rw [ih _ (by simp only [List.length_cons] at h; omega), zero_mul]
    · subst c
      rw [ih _ (by simp only [List.length_cons] at h; omega), zero_mul]
    · rw [ih _ (hO hSucc), zero_mul]
    · simp

/-- The last potentially nonzero superdiagonal of the inverse is fixed
by the number of rows, independently of either transfer pattern. -/
theorem stripInverse_apply_eq_pow_of_width {n : ℕ} (rows : List (Fin n → ℝ)) (i j : Fin n)
    (h : i.val + rows.length = j.val) : stripInverse rows i j = (-1:ℝ)^rows.length := by
  induction rows generalizing j with
  | nil =>
    have he : i = j := Fin.ext (by simpa using h)
    simp [stripInverse, he]
  | cons w rows ih =>
    have hj : j.val ≠ 0 := by simp only [List.length_cons] at h; omega
    let p : Fin n := ⟨j.val-1, (Nat.sub_le ..).trans_lt j.isLt⟩
    have hp : p.val+1 = j.val := by dsimp [p]; omega
    have hpj : p ≠ j := fun he ↦ by have := congrArg Fin.val he; omega
    rw [stripInverse_cons, Matrix.mul_apply, sum_eq_single p]
    · rw [stripRowInverse, ite_eq_right hpj, ite_eq_left hp, zero_sub,
        ih p (by simp only [List.length_cons] at h; omega), List.length_cons, pow_succ]
    · intro c _ hc
      by_cases he : c = j
      · subst c
        rw [stripInverse_apply_eq_zero_of_width rows i j (by simp only [List.length_cons] at h; omega), zero_mul]
      · have h' : c.val+1 ≠ j.val := fun hh ↦ hc (Fin.ext (by omega))
        simp [stripRowInverse, he, h']
    · simp

end HalfSpaceKPZ.Polymer
